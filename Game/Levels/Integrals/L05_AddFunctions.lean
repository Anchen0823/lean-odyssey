import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 5
Title "积分对被积函数可加"
Introduction "这次两台仪器在同一段航程上分别给出 f x 与 g x，调度员想计算它们的总累积量。\n\n上一关拆分的是区间，本关拆分的是被积函数。题面中的 hf、hg 是关于同一有向区间及同一测度 volume 的可积性证书。"

Statement (f g : ℝ → ℝ) (a b : ℝ) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) : (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x := by
  Hint "查看 `intervalIntegral.integral_add`，它需要的两份证书是否就是 hf、hg？"
  Hint (hidden := true) "`exact intervalIntegral.integral_add hf hg`。"
  exact intervalIntegral.integral_add hf hg

Conclusion "积分对可积函数的加法具有线性性。因此可以将复杂的被积函数拆为几个容易计算的部分，同时保留必要的可积性条件。"

/-- 将两项可积函数的和的积分拆开。 -/
TheoremDoc intervalIntegral.integral_add as "intervalIntegral.integral_add" in "微分与积分"
NewTheorem intervalIntegral.integral_add
