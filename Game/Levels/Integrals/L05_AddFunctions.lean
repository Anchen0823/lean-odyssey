import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 5
Title "积分对被积函数可加"
Introduction "区分拆区间与拆函数，确认两个函数的可积性在哪一步需要。\n\n相关练习：[拆成两个相邻区间](../integrals/4)。"

Statement (f g : ℝ → ℝ) (a b : ℝ) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) : (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x := by
  Hint "积分的线性法则需要分别检查 hf 与 hg。输入 `exact intervalIntegral.integral_add hf hg`。"
  Hint (hidden := true) "用 intervalIntegral.integral_add hf hg。"
  exact intervalIntegral.integral_add hf hg

Conclusion "现在可以把较复杂的函数拆成若干已知积分。"

/-- 将两项可积函数的和的积分拆开。 -/
TheoremDoc intervalIntegral.integral_add as "intervalIntegral.integral_add" in "微分与积分"
NewTheorem intervalIntegral.integral_add
