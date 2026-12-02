import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace OdysseyTest.Integrals

/-- 重合端点没有净面积 -/
theorem zeroLength (f : ℝ → ℝ) (a : ℝ) : (∫ x in a..a, f x) = 0 := by
  simp

/-- 交换端点改变符号 -/
theorem reverseDirection (f : ℝ → ℝ) (a b : ℝ) : (∫ x in b..a, f x) + (∫ x in a..b, f x) = 0 := by
  have h := intervalIntegral.integral_symm (f := f) (μ := volume) a b
  linarith

/-- 常数函数的有向面积 -/
theorem constantArea (a b c : ℝ) : (∫ _x in a..b, c) = (b-a)*c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]

/-- 拆成两个相邻区间 -/
theorem splitInterval (f : ℝ → ℝ) (a b c : ℝ) (hf : Continuous f) : (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x := by
  apply intervalIntegral.integral_add_adjacent_intervals <;> exact hf.intervalIntegrable _ _

/-- 积分对被积函数可加 -/
theorem addFunctions (f g : ℝ → ℝ) (a b : ℝ) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) : (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_add hf hg]

/-- 幂函数积分与一次函数 -/
theorem integrateIdentity (a b : ℝ) : (∫ x in a..b, x) = (b^2-a^2)/2 := by
  have h := integral_pow (a := a) (b := b) (n := 1)
  simpa only [pow_one, Nat.reduceAdd, Nat.cast_one, one_add_one_eq_two] using h

/-- 由原函数计算定积分 -/
theorem fundamentalTheorem (F f : ℝ → ℝ) (a b : ℝ) (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) : (∫ x in a..b, f x) = F b-F a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)

/-- 挑战：计算整条仿射函数的积分 -/
theorem affineArea (a b c : ℝ) : (∫ x in a..b, x+c) = (b^2-a^2)/2 + (b-a)*c := by
  have split := intervalIntegral.integral_add (f := fun x : ℝ => x) (g := fun _ : ℝ => c) (a := a) (b := b) (μ := volume) (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
  simpa [integral_id, intervalIntegral.integral_const, smul_eq_mul] using split

/-- 挑战：用区间积分恢复中点函数值 -/
theorem recoverIncrement (F f : ℝ → ℝ) (a b c : ℝ) (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) (h : (∫ x in a..b, f x) = ∫ x in b..c, f x) : 2*F b = F a+F c := by
  repeat rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)] at h
  linarith

end OdysseyTest.Integrals
