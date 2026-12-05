import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 2
Title "交换端点改变符号"
Introduction "沿同一段区间往返，算出总积累量。\n\n相关练习：[重合端点没有净面积](../integrals/1)。"

Statement (f : ℝ → ℝ) (a b : ℝ) : (∫ x in b..a, f x) + (∫ x in a..b, f x) = 0 := by
  Hint "先用端点交换的公式改写第一项，再消去相反数。输入 `rw [intervalIntegral.integral_symm a b, neg_add_cancel]`。"
  Hint (hidden := true) "用 intervalIntegral.integral_symm a b 改写从 b 到 a 的积分。"
  rw [intervalIntegral.integral_symm a b, neg_add_cancel]

Conclusion "定积分记录方向，两个积分能相消而不要求 a ≤ b。"

/-- 互换定积分两端点会得到相反数。 -/
TheoremDoc intervalIntegral.integral_symm as "intervalIntegral.integral_symm" in "微分与积分"

/-- 一个数的相反数与它相加为零。 -/
TheoremDoc neg_add_cancel as "neg_add_cancel" in "微分与积分"
NewTheorem intervalIntegral.integral_symm neg_add_cancel
