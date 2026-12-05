import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 2
Title "交换端点改变符号"
Introduction "航船沿一段航程从 a 到 b，又从 b 返回 a。调度员希望核对两段有向积分相加是否为零。\n\n有向积分交换端点会改变符号，不是简单地保持相同面积。先用端点交换公式改写第一项，再计算相反数之和。"

Statement (f : ℝ → ℝ) (a b : ℝ) : (∫ x in b..a, f x) + (∫ x in a..b, f x) = 0 := by
  Hint "使用 `intervalIntegral.integral_symm a b` 将从 b 到 a 的积分换成从 a 到 b 的积分的相反数。"
  Hint (hidden := true) "`rw [intervalIntegral.integral_symm a b, neg_add_cancel]`。"
  rw [intervalIntegral.integral_symm a b, neg_add_cancel]

Conclusion "往返的有向积分彼此抵消。即使 a 大于 b，这一关系仍然成立，因为区间积分本身已经包含方向。"

/-- 互换定积分两端点会得到相反数。 -/
TheoremDoc intervalIntegral.integral_symm as "intervalIntegral.integral_symm" in "微分与积分"

/-- 一个数的相反数与它相加为零。 -/
TheoremDoc neg_add_cancel as "neg_add_cancel" in "微分与积分"
NewTheorem intervalIntegral.integral_symm neg_add_cancel
