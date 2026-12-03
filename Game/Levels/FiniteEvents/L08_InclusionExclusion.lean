import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 8
Title "挑战：含重叠的事件"
Introduction "用公共部分修正把两个事件直接相加得到的数值。\n\n同时发生的结果属于两个事件。核对它在等式两边分别被计了几次。 需要回看相关练习时，可打开[比较两枚偏币](../finiteevents/7)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s t : Finset Ω) : P.mass (s ∪ t) = P.mass s + P.mass t - P.mass (s ∩ t) := by
  apply eq_sub_of_add_eq
  exact Finset.sum_union_inter

Conclusion "并集公式能精确处理属于两个事件的点。"

/-- 并集与交集的和恰好修正重复计数。 -/
TheoremDoc Finset.sum_union_inter as "Finset.sum_union_inter" in "有限概率与耦合"
NewTheorem Finset.sum_union_inter
