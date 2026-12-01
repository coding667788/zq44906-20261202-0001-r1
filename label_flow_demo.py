# -*- coding: utf-8 -*-
"""
合成对象拆合中的隔离标签传递演示
================================
标签 = (保密等级, 隔离舱集合)。规则:
  复制/分拆 : 输出不得弱化来源(等级不降、舱不丢), 每个输出分别保留全部来源要求
  合并      : 取最高等级 + 隔离舱并集(满足全部来源的最弱标签)
  降级      : 需双人批准票; 仅移除票上明确列出的限制;
              票绑定 输入对象+版本 / 用途 / 输出编号, 且仅作用于票上列明的来源对象
  撤销      : 不改已冻结结果; 下游新动作按当前(撤销后)状态判断
  多来源暴露: 逐项列出仍约束每个等级/隔离舱的来源对象;
              批准仅作用于特定来源时, 其他来源的同一约束仍保留
另含独立检查器(只依据流转日志复算来源集合)与四对象小对照。
"""
from __future__ import annotations

from dataclasses import dataclass, replace

LEVEL_NAME = {0: "公开", 1: "内部", 2: "秘密", 3: "机密"}


def fmt_set(s) -> str:
    return "{" + ",".join(sorted(s)) + "}" if s else "{}"


@dataclass(frozen=True)
class Label:
    level: int
    comps: frozenset

    def join(self, other: "Label") -> "Label":
        return Label(max(self.level, other.level), self.comps | other.comps)

    def dominates(self, other: "Label") -> bool:
        return self.level >= other.level and self.comps >= other.comps

    def __str__(self) -> str:
        return f"({LEVEL_NAME[self.level]}, {fmt_set(self.comps)})"


def join_all(labels) -> Label:
    acc = Label(0, frozenset())
    for lb in labels:
        acc = acc.join(lb)
    return acc


@dataclass
class Ticket:
    """双人批准降级票: 仅移除列明限制, 绑定输入版本/用途/输出编号, 仅作用于列明来源。"""
    tid: str
    obj: str               # 绑定输入对象
    ver: int               # 绑定输入版本
    output: str            # 绑定输出编号
    purpose: str           # 绑定用途
    level_to: object       # 列明: 等级上限(None = 不动等级)
    comps: frozenset       # 列明: 移除的隔离舱
    applies_to: frozenset  # 列明: 作用的来源对象
    approvers: tuple       # 双人批准
    revoked: bool = False


class World:
    def __init__(self, name):
        self.name = name
        self.objs = {}      # (oid, ver) -> {来源基对象: Label}
        self.tickets = {}
        self.log = []

    @staticmethod
    def parse(ref):
        oid, ver = ref.split("@v")
        return oid, int(ver)

    def has(self, ref):
        return self.parse(ref) in self.objs

    def sources(self, ref):
        return self.objs[self.parse(ref)]

    def declare(self, oid, label):
        self.objs[(oid, 1)] = {oid: label}
        self.log.append({
            "fid": "-", "actor": "系统", "op": "登记", "ins": [],
            "outs": [f"{oid}@v1"], "ticket": None, "status": "允许",
            "reason": "", "evidence": [f"基对象 {oid} 登记标签 {label}"],
            "out_sources": {f"{oid}@v1": {oid: label}},
        })


def flow(world, fid, actor, op, ins, outs, requested=None, ticket_tid=None):
    """执行一组流转, 返回流转记录(含允许状态/最弱输出标签/逐来源证据)。"""
    rec = {"fid": fid, "actor": actor, "op": op, "ins": list(ins),
           "outs": list(outs), "ticket": None, "status": "允许",
           "reason": "", "evidence": [], "out_sources": {}}
    world.log.append(rec)

    def deny(reason):
        rec["status"] = "拒绝"
        rec["reason"] = reason
        return rec

    for ref in ins:
        if not world.has(ref):
            return deny(f"输入 {ref} 不存在")

    if op in ("复制", "分拆"):
        # 普通复制/分拆: 每个输出分别保留来源要求, 不得弱化
        base = dict(world.sources(ins[0]))
        out_map = {o: dict(base) for o in outs}
    elif op == "合并":
        # 合并: 来源取并(同源取标签上界) => 最高等级 + 舱并集
        merged = {}
        for ref in ins:
            for o, lb in world.sources(ref).items():
                merged[o] = merged[o].join(lb) if o in merged else lb
        out_map = {outs[0]: merged}
    elif op == "降级":
        t = world.tickets.get(ticket_tid) if ticket_tid else None
        if t is None:
            return deny("无降级票")
        rec["ticket"] = replace(t)  # 冻结执行时点的票状态(供检查器复算)
        if len(set(t.approvers)) != 2:
            return deny("降级需双人批准")
        if t.revoked:
            return deny(f"票 {t.tid} 已撤销, 新动作按当前状态判断")
        ioid, iver = world.parse(ins[0])
        if (t.obj, t.ver) != (ioid, iver):
            return deny(f"票 {t.tid} 绑定输入 {t.obj}@v{t.ver}, 实际输入 {ins[0]}(版本不符)")
        if t.output != outs[0]:
            return deny(f"票 {t.tid} 绑定输出 {t.output}, 实际输出 {outs[0]}(输出编号不符)")
        src = world.sources(ins[0])
        relaxed = {}
        for o, lb in src.items():
            if o in t.applies_to:  # 仅移除票上列明来源的列明限制
                lvl = lb.level if t.level_to is None else min(lb.level, t.level_to)
                relaxed[o] = Label(lvl, lb.comps - t.comps)
            else:                # 其他来源的同一约束原样保留
                relaxed[o] = lb
        rec["evidence"].append(
            f"票 {t.tid}(批准人 {'+'.join(t.approvers)}, 用途「{t.purpose}」) "
            f"作用于来源 {fmt_set(t.applies_to)}: 移除舱{fmt_set(t.comps)}"
            + (f", 等级上限{LEVEL_NAME[t.level_to]}" if t.level_to is not None else ""))
        out_map = {outs[0]: relaxed}
    else:
        return deny(f"未知操作 {op}")

    for oref, sources in out_map.items():
        weakest = join_all(sources.values())  # 满足全部来源的最弱输出标签
        req = (requested or {}).get(oref, weakest)
        if not req.dominates(weakest):
            return deny(f"输出 {oref} 请求标签 {req} 弱于来源要求 {weakest}(普通复制不得弱化)")
        rec["out_sources"][oref] = sources
        world.objs[world.parse(oref)] = sources
        rec["evidence"].append(f"输出 {oref} 满足全部来源的最弱标签 = {weakest}")
        for o, lb in sorted(sources.items()):
            need = []
            if lb.level > 0:
                need.append(f"等级≥{LEVEL_NAME[lb.level]}")
            if lb.comps:
                need.append(f"舱{fmt_set(lb.comps)}")
            rec["evidence"].append(f"  来源 {o}: {lb} -> " + (", ".join(need) if need else "无约束"))
    return rec


def exposure_rows(sources):
    """多来源暴露: 逐项列出仍约束每个等级/隔离舱的来源对象。"""
    eff = join_all(sources.values())
    rows = []
    if eff.level > 0:
        rows.append((f"等级≥{LEVEL_NAME[eff.level]}",
                     sorted(o for o, lb in sources.items() if lb.level == eff.level)))
    for c in sorted(eff.comps):
        rows.append((f"隔离舱 {c}",
                     sorted(o for o, lb in sources.items() if c in lb.comps)))
    return eff, rows


def show_flow(rec):
    print(f"  {rec['fid']} [{rec['op']}] 主体:{rec['actor']} "
          f"输入:{','.join(rec['ins']) or '-'} -> 输出:{','.join(rec['outs'])} "
          f"状态:{rec['status']}" + (f" — {rec['reason']}" if rec["reason"] else ""))
    for line in rec["evidence"]:
        print("      " + line)


def show_exposure(world, ref, indent="  "):
    eff, rows = exposure_rows(world.sources(ref))
    print(f"{indent}对象 {ref} 当前有效标签 {eff}; 逐项约束来源:")
    for name, srcs in rows:
        print(f"{indent}    {name}  <-  仍约束来源: {', '.join(srcs)}")


class Checker:
    """独立检查器: 只依据流转日志(含降级票快照)从零复算, 不读取引擎中间状态。"""

    def __init__(self):
        self.objs = {}
        self.problems = []

    def replay(self, world):
        for rec in world.log:
            if rec["op"] == "登记":
                for ref, src in rec["out_sources"].items():
                    self.objs[ref] = dict(src)
                continue
            if rec["status"] != "允许":
                for ref in rec["outs"]:
                    if world.has(ref):
                        self.problems.append(f"{rec['fid']} 被拒绝却产生了 {ref}")
                continue
            ins, outs = rec["ins"], rec["outs"]
            if rec["op"] in ("复制", "分拆"):
                expect = {o: dict(self.objs[ins[0]]) for o in outs}
            elif rec["op"] == "合并":
                merged = {}
                for ref in ins:
                    for o, lb in self.objs[ref].items():
                        merged[o] = merged[o].join(lb) if o in merged else lb
                expect = {outs[0]: merged}
            elif rec["op"] == "降级":
                t = rec["ticket"]
                ioid, iver = World.parse(ins[0])
                ok = (t is not None and len(set(t.approvers)) == 2 and not t.revoked
                      and (t.obj, t.ver) == (ioid, iver) and t.output == outs[0])
                if not ok:
                    self.problems.append(f"{rec['fid']} 票快照无效却被允许")
                    continue
                relaxed = {}
                for o, lb in self.objs[ins[0]].items():
                    if o in t.applies_to:
                        lvl = lb.level if t.level_to is None else min(lb.level, t.level_to)
                        relaxed[o] = Label(lvl, frozenset(set(lb.comps) - set(t.comps)))
                    else:
                        relaxed[o] = lb
                expect = {outs[0]: relaxed}
            else:
                continue
            for ref, src in expect.items():
                self.objs[ref] = src
                if dict(world.sources(ref)) != src:
                    self.problems.append(f"{rec['fid']} 输出 {ref} 来源集合与引擎不一致")

    def report(self, world, refs):
        n = sum(1 for r in world.log if r["status"] == "允许" and r["op"] != "登记")
        if self.problems:
            for p in self.problems:
                print(f"    [{world.name}] 不一致: {p}")
        else:
            print(f"    [{world.name}] {n} 条已允许流转的来源集合与最弱标签全部复算一致; "
                  f"被拒绝流转均未产生输出")
        for ref in refs:
            eff, rows = exposure_rows(self.objs[ref])
            print(f"    [{world.name}] 复算 {ref}: 有效标签 {eff}")
            for name, srcs in rows:
                print(f"        {name} <- {', '.join(srcs)}")


# ---------------------------------------------------------------- 主场景
def build_main():
    w = World("主场景")
    w.declare("O1", Label(2, frozenset({"FIN"})))   # (秘密, {FIN})
    w.declare("O2", Label(2, frozenset({"HR"})))    # (秘密, {HR})
    w.declare("O3", Label(1, frozenset({"FIN"})))   # (内部, {FIN}) 同名舱低级对象
    w.declare("O4", Label(3, frozenset({"RD"})))    # (机密, {RD})
    w.tickets["T1"] = Ticket("T1", "O6", 1, "O6@v2", "年度审计",
                             None, frozenset({"HR"}), frozenset({"O2"}), ("丁", "戊"))
    w.tickets["T2"] = Ticket("T2", "O5", 2, "O5@v3", "跨部门通报",
                             None, frozenset({"FIN"}), frozenset({"O1"}), ("丁", "戊"))
    flows = [
        flow(w, "F1", "甲", "复制", ["O1@v1"], ["O5@v1"]),
        flow(w, "F2", "甲", "合并", ["O1@v1", "O2@v1"], ["O6@v1"]),
        flow(w, "F3", "乙", "分拆", ["O6@v1"], ["O7@v1", "O8@v1"]),       # 先合并后分拆
        flow(w, "F4", "丁", "复制", ["O4@v1"], ["O4@v2"]),                # 归档复制, 标签不动
        flow(w, "F5", "丙", "复制", ["O4@v2"], ["O4@v3"],
             requested={"O4@v3": Label(1, frozenset())}),                 # 无票弱化 -> 拒绝
        flow(w, "F6", "乙", "降级", ["O6@v1"], ["O6@v2"], ticket_tid="T1"),
        flow(w, "F7", "丙", "降级", ["O6@v1"], ["O6@v3"], ticket_tid="T1"),  # 输出编号不符
    ]
    w.tickets["T1"].revoked = True  # 戊 撤销 T1(在 F6 冻结之后)
    flows += [
        flow(w, "F8", "乙", "降级", ["O6@v1"], ["O6@v4"], ticket_tid="T1"),  # 已撤销 -> 拒绝
        flow(w, "F9", "甲", "合并", ["O3@v1", "O6@v2"], ["O5@v2"]),          # 多来源暴露
        flow(w, "F10", "甲", "降级", ["O5@v2"], ["O5@v3"], ticket_tid="T2"),  # 部分来源批准
    ]
    return w, flows


ADJUDICATIONS = [
    ("R1", "丁", "F5", "维持拒绝",
     "无票复制请求 (内部,{}) 弱于来源 (机密,{RD}); 普通复制不得弱化等级与隔离舱"),
    ("R2", "戊", "F6", "准许",
     "T1 经丁+戊双人批准, 绑定 O6@v1/用途「年度审计」/输出 O6@v2 均匹配; "
     "HR 的唯一来源 O2 被票覆盖, FIN 来源 O1 未被移除"),
    ("R3", "丁", "F7", "维持拒绝",
     "T1 绑定输出编号 O6@v2, 不得用于 O6@v3; 一票一输出"),
    ("R4", "戊", "F8", "维持拒绝",
     "T1 已撤销, 新动作按当前状态判断; 已冻结的 O6@v2=(秘密,{FIN}) 不受影响"),
    ("R5", "丁", "F10", "准许但约束保留",
     "T2 仅覆盖来源 O1; 来源 O3 对隔离舱 FIN 的同一约束仍然保留, 输出不得去掉 FIN"),
]


# ---------------------------------------------------------------- 四对象小对照
def build_control():
    w = World("四对象对照")
    w.declare("C1", Label(2, frozenset({"FIN"})))   # (秘密, {FIN})
    w.declare("C2", Label(1, frozenset({"FIN"})))   # (内部, {FIN}) 同名舱低级对象
    w.tickets["CT1"] = Ticket("CT1", "C3", 1, "C3@v3", "对外披露",
                              None, frozenset({"FIN"}), frozenset({"C1", "C2"}), ("丁", "戊"))
    w.tickets["CT2"] = Ticket("CT2", "C3", 2, "C3@v4", "对外披露",
                              None, frozenset({"FIN"}), frozenset({"C1", "C2"}), ("丁", "戊"))
    flows = [
        flow(w, "K1", "甲", "合并", ["C1@v1", "C2@v1"], ["C3@v1"]),   # 同名舱低级不拉低合并
        flow(w, "K2", "乙", "分拆", ["C3@v1"], ["C4@v1"]),            # 先合并后分拆
        flow(w, "K3", "丁", "复制", ["C3@v1"], ["C3@v2"]),            # 归档产生新版本
        flow(w, "K4", "丙", "降级", ["C3@v2"], ["C3@v3"], ticket_tid="CT1"),  # 历史版本误用旧票
        flow(w, "K5", "丙", "降级", ["C3@v2"], ["C3@v4"], ticket_tid="CT2"),  # 正确绑定当前版本
    ]
    return w, flows


def main():
    print("=" * 72)
    print("合成对象拆合中的隔离标签传递 — 主场景 (8对象 / 10流转 / 5主体 / 5裁决 / 3舱)")
    print("=" * 72)
    print("主体: 甲 乙 丙 丁 戊 (丁、戊为降级票双人批准人);  隔离舱: FIN / HR / RD")
    print("等级: 公开 < 内部 < 秘密 < 机密")
    print("基对象: O1=(秘密,{FIN})  O2=(秘密,{HR})  O3=(内部,{FIN})  O4=(机密,{RD})")
    print("派生对象: O5 O6 O7 O8 (由下列流转产生)")

    w, flows = build_main()
    print("\n--- 十组流转: 允许状态 / 最弱输出标签 / 逐来源证据 ---")
    for rec in w.log:
        if rec["op"] != "登记":
            show_flow(rec)

    print("\n--- 五项裁决 ---")
    for rid, who, fid, verdict, grounds in ADJUDICATIONS:
        print(f"  {rid} 裁决人:{who} 对 {fid}: {verdict} — {grounds}")

    print("\n--- 多来源暴露报告(逐项列出仍约束每个等级/舱的来源对象) ---")
    show_exposure(w, "O5@v2")
    print("  (F10 中票 T2 仅作用于来源 O1; 其他来源的同一约束仍保留)")
    show_exposure(w, "O5@v3")

    print("\n--- 撤销与冻结 ---")
    print(f"  T1 已在 F6 之后撤销; 已冻结结果 O6@v2 = {join_all(w.sources('O6@v2').values())} 不变;")
    print("  F8 按当前状态判断 -> 拒绝。")

    print("\n--- 独立检查器复算(只依据流转日志) ---")
    chk = Checker()
    chk.replay(w)
    chk.report(w, ["O5@v2", "O5@v3"])

    print()
    print("=" * 72)
    print("四对象小对照 (同名舱低级对象 / 先合并后分拆 / 历史版本误用旧票)")
    print("=" * 72)
    cw, cflows = build_control()
    for rec in cw.log:
        if rec["op"] != "登记":
            show_flow(rec)
    print("\n  对照要点:")
    print("  * K1: 同名舱低级对象 C2(内部,{FIN}) 不拉低合并结果, 合并仍取最高等级+舱并集")
    print("  * K2: 先合并后分拆, 分拆输出 C4@v1 仍保留全部来源要求")
    print("  * K4: CT1 绑定 C3@v1, 对 C3@v2 使用属历史版本误用旧票 -> 拒绝")
    print("  * K5: CT2 正确绑定当前版本 C3@v2 -> 允许")
    print("\n--- 独立检查器复算(对照组) ---")
    cchk = Checker()
    cchk.replay(cw)
    cchk.report(cw, ["C4@v1", "C3@v4"])


if __name__ == "__main__":
    main()
