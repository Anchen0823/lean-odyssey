import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 3
Title "常数函数的有向面积"
Introduction "把区间长度与常数值组合起来，保留长度的符号。\n\n相关练习：[交换端点改变符号](../integrals/2)。"

Statement (a b c : ℝ) : (∫ _x in a..b, c) = (b-a)*c := by
  Hint "实数上的标量乘法可以读成普通乘法。输入 `simpa only [smul_eq_mul] using (intervalIntegral.integral_const (a := a) (b := b) c)`。"
  Hint (hidden := true) "intervalIntegral.integral_const 的结果是标量作用，smul_eq_mul 可继续化简。"
  simpa only [smul_eq_mul] using (intervalIntegral.integral_const (a := a) (b := b) c)

Conclusion "当 b 小于 a 时，代数公式仍然记录反向的积分。"

/-- 常数函数的区间积分由有向长度与该常数给出。 -/
TheoremDoc intervalIntegral.integral_const as "intervalIntegral.integral_const" in "微分与积分"

/-- 实数对实数的标量乘法等于普通乘法。 -/
TheoremDoc smul_eq_mul as "smul_eq_mul" in "微分与积分"
NewTheorem intervalIntegral.integral_const smul_eq_mul
