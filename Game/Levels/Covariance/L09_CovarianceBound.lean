import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 9
Title "挑战：协方差的平方上界"
Introduction "调度员希望为任意两种有限随机收益的共同波动建立一个只依赖各自方差的上界。\n\n这是独立综合挑战。请证明协方差的平方不超过两个方差的乘积，题面没有假设方差严格为正。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : (P.cov X Y)^2 ≤ P.variance X * P.variance Y := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact mul_nonneg (P.nonneg i) (sq_nonneg _)
  · intro i _
    exact mul_nonneg (P.nonneg i) (sq_nonneg _)
  · intro i _
    apply le_of_eq
    ring

Conclusion "加权有限和上的柯西不等式给出了这个界。使用平方形式避免了除以标准差，因此即使其中一个方差为零，结论依然有效。"

/-- 从逐点平方界与非负界得到两个有限和乘积的柯西上界。 -/
TheoremDoc Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul as "Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul" in "期望与协方差"

/-- 由相等导出非严格不等式。 -/
TheoremDoc le_of_eq as "le_of_eq" in "期望与协方差"
NewTheorem Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul le_of_eq
