import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 3
Title "常数函数的有向面积"
Introduction "航程中某种读数恒为 c。调度员希望从区间长度直接计算累积量，而不必把航程分成很多小段。\n\n常数函数的有向积分是 (b-a)*c。库中的公式使用标量作用来描述这一关系；在实数上，标量乘法就是普通乘法。"

Statement (a b c : ℝ) : (∫ _x in a..b, c) = (b-a)*c := by
  Hint "检查 `intervalIntegral.integral_const` 的结论，注意它使用的是标量乘法。"
  Hint (hidden := true) "用 `simpa only [smul_eq_mul] using (intervalIntegral.integral_const (a := a) (b := b) c)`。"
  simpa only [smul_eq_mul] using (intervalIntegral.integral_const (a := a) (b := b) c)

Conclusion "常数积分将固定读数乘以有向长度。当 b < a 时，长度 b-a 的负号自然表示反向积分。"

/-- 常数函数的区间积分由有向长度与该常数给出。 -/
TheoremDoc intervalIntegral.integral_const as "intervalIntegral.integral_const" in "微分与积分"

/-- 实数对实数的标量乘法等于普通乘法。 -/
TheoremDoc smul_eq_mul as "smul_eq_mul" in "微分与积分"
NewTheorem intervalIntegral.integral_const smul_eq_mul
