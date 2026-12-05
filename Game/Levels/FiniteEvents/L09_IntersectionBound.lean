import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 9
Title "挑战：只知道边缘概率"
Introduction "气象站只公布两类警报概率的下界 a、b，没有提供它们之间的依赖关系。调度员希望知道两类警报同时出现的概率至少是多少。\n\n这是独立综合挑战。请在不增加独立性或互斥性假设的情况下，证明题面给出的交集概率下界。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s t : Finset Ω) (a b : ℝ) (hs : a ≤ P.mass s) (ht : b ≤ P.mass t) : a+b-1 ≤ P.mass (s ∩ t) := by
  have unionBound : P.mass (s ∪ t) ≤ 1 := P.total ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (s ∪ t)) (fun i _ _ => P.nonneg i)
  have count : P.mass (s ∪ t) + P.mass (s ∩ t) = P.mass s + P.mass t := Finset.sum_union_inter
  linarith

Conclusion "并集概率不超过 1，再结合容斥公式，就能得到交集概率至少为 a+b-1。若这个下界为负，它仍然成立，但可能不如概率非负提供的下界有用。"

/-- 每个有限事件都包含在整个样本空间内。 -/
TheoremDoc Finset.subset_univ as "Finset.subset_univ" in "有限概率与耦合"
NewTheorem Finset.subset_univ
