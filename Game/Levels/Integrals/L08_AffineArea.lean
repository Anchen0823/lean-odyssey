import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 8
Title "挑战：计算整条仿射函数的积分"
Introduction "调度员需要计算仿射读数 x+c 在任意有向区间上的累积量，并将结果写成两个容易核验的部分。\n\n这是独立挑战。请证明题面中的积分等式，并留意端点不一定按从小到大的顺序排列。"

Statement (a b c : ℝ) : (∫ x in a..b, x+c) = (b^2-a^2)/2 + (b-a)*c := by
  rw [intervalIntegral.integral_add (f := fun x : ℝ => x) (g := fun _ : ℝ => c) (a := a) (b := b) (μ := volume) (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const, smul_eq_mul]

Conclusion "将 x+c 分解为恒等函数与常数函数，并为两项提供区间可积性，再应用积分的加法公式，便得到两部分有向面积之和。"
