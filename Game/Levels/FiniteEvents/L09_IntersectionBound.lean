import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 9
Title "挑战：只知道边缘概率"
Introduction "两个事件各自达到给定概率。证明它们同时发生的概率至少为两者之和减一。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s t : Finset Ω) (a b : ℝ) (hs : a ≤ P.mass s) (ht : b ≤ P.mass t) : a+b-1 ≤ P.mass (s ∩ t) := by
  have unionBound : P.mass (s ∪ t) ≤ 1 := P.total ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (s ∪ t)) (fun i _ _ => P.nonneg i)
  have count : P.mass (s ∪ t) + P.mass (s ∩ t) = P.mass s + P.mass t := Finset.sum_union_inter
  linarith

Conclusion "这个下界对任意两个事件成立，无须假定独立。"

/-- 每个有限事件都包含在整个样本空间内。 -/
TheoremDoc Finset.subset_univ as "Finset.subset_univ" in "有限概率与耦合"
NewTheorem Finset.subset_univ
