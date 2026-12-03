import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 9
Title "挑战：协方差的平方上界"
Introduction "对任意有限分布证明协方差的平方不超过两个方差的乘积，包括方差为零的情形。\n\n目标对任意收益成立，包括其中一个收益是常数、方差等于零的情况。 需要回看相关练习时，可打开[两个收益相加后的方差](../covariance/7)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : (P.cov X Y)^2 ≤ P.variance X * P.variance Y := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact mul_nonneg (P.nonneg i) (sq_nonneg _)
  · intro i _
    exact mul_nonneg (P.nonneg i) (sq_nonneg _)
  · intro i _
    apply le_of_eq
    ring

Conclusion "加权有限和的柯西不等式直接给出边界，方差为零时也无需相除。"

/-- 从逐点平方界与非负界得到两个有限和乘积的柯西上界。 -/
TheoremDoc Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul as "Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul" in "期望与协方差"

/-- 由相等导出非严格不等式。 -/
TheoremDoc le_of_eq as "le_of_eq" in "期望与协方差"
NewTheorem Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul le_of_eq
