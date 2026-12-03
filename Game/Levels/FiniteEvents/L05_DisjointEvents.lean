import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 5
Title "互斥事件相加"
Introduction "为两个事件的可加性提供互斥条件。\n\n相关练习：[扩大事件](../finiteevents/4)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) {s t : Finset Ω} (h : Disjoint s t) : P.mass (s ∪ t) = P.mass s + P.mass t := by
  Hint "互斥使并集求和的两项没有重叠。输入 `exact Finset.sum_union h`。"
  Hint (hidden := true) "Finset.sum_union 需要互斥证明。"
  exact Finset.sum_union h

Conclusion "非互斥的两项相加时要扣除重叠。"

/-- 互斥的两部分可分别求和后相加。 -/
TheoremDoc Finset.sum_union as "Finset.sum_union" in "有限概率与耦合"
NewTheorem Finset.sum_union
