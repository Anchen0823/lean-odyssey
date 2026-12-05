import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 8
Title "挑战：计算整条仿射函数的积分"
Introduction "为两个加数提供可积性证明，然后合并一次函数积分与矩形面积。\n\n定积分给出区间上的总量，两个加数都要在题设的区间里解释。 需要回看相关练习时，可打开[由原函数计算定积分](../integrals/7)。"

Statement (a b c : ℝ) : (∫ x in a..b, x+c) = (b^2-a^2)/2 + (b-a)*c := by
  rw [intervalIntegral.integral_add (f := fun x : ℝ => x) (g := fun _ : ℝ => c) (a := a) (b := b) (μ := volume) (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const, smul_eq_mul]

Conclusion "图形的有向面积分解对应于积分的线性法则。"
