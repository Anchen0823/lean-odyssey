import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 9
Title "挑战：用区间积分恢复中点函数值"
Introduction "相邻两段积累了相同的量，独立把积分条件转成三个原函数值之间的等式。\n\n已知量写成积分，所求量写成原函数值。留意两个相邻区间共享哪个端点。 需要回看相关练习时，可打开[由原函数计算定积分](../integrals/7)。"

Statement (F f : ℝ → ℝ) (a b c : ℝ) (hF : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) (h : (∫ x in a..b, f x) = ∫ x in b..c, f x) : 2*F b = F a+F c := by
  have first := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => hF x) (hf.intervalIntegrable _ _)
  have second := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := c) (fun x _ => hF x) (hf.intervalIntegrable _ _)
  linarith

Conclusion "积分条件给出的是函数值的中点关系，不要求输入 b 是区间的几何中点。"
