import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 9
Title "挑战：用区间积分恢复中点函数值"
Introduction "航线有三个记录点 a、b、c，两段有向积分恰好相等。已知 F 的导数为 f，调度员想推导三个记录点处的 F 值之间的关系。\n\n这是独立综合挑战。请证明 2*F b = F a+F c。题面并没有假设 b 是 a 与 c 的几何中点。"

Statement (F f : ℝ → ℝ) (a b c : ℝ) (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) (h : (∫ x in a..b, f x) = ∫ x in b..c, f x) : 2*F b = F a+F c := by
  have first := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => hF x) (hf.intervalIntegrable _ _)
  have second := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := c) (fun x _ => hF x) (hf.intervalIntegrable _ _)
  linarith

Conclusion "微积分基本定理将两段积分分别变成 F b-F a 与 F c-F b；它们相等就意味着 F b 是两个端点函数值的平均值，而不是输入点的平均值。"
