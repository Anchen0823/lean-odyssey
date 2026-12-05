import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 8
Title "挑战：含重叠的事件"
Introduction "调度员收到两类可能同时触发的警报。现在不能再假设它们互斥，必须准确计算至少出现其中一类的概率。\n\n这是独立挑战。请证明题面给出的并集概率公式，允许 s 与 t 有公共样本点。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s t : Finset Ω) : P.mass (s ∪ t) = P.mass s + P.mass t - P.mass (s ∩ t) := by
  apply eq_sub_of_add_eq
  exact Finset.sum_union_inter

Conclusion "交集中的每个样本点在两项概率之和里被计算两次，因此需要减去一次交集概率。这就是有限概率的容斥公式。"

/-- 并集与交集的和恰好修正重复计数。 -/
TheoremDoc Finset.sum_union_inter as "Finset.sum_union_inter" in "有限概率与耦合"
NewTheorem Finset.sum_union_inter
