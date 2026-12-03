import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 4
Title "拆成两个相邻区间"
Introduction "从连续性给出两段各自的可积性，再用相邻区间可加性合并。\n\n相关练习：[常数函数的有向面积](../integrals/3)。"

Statement (f : ℝ → ℝ) (a b c : ℝ) (hf : Continuous f) : (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x := by
  Hint "对 [a,b] 和 [b,c] 需要分别提供 IntervalIntegrable 证书。"
  Hint (hidden := true) "hf.intervalIntegrable _ _ 可以在给定端点之间构造所需证书。 输入 `exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)`。"
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

Conclusion "中间端点可以用来分段处理被积函数。"

/-- 沿相邻区间的积分相加得到全段积分。 -/
TheoremDoc intervalIntegral.integral_add_adjacent_intervals as "intervalIntegral.integral_add_adjacent_intervals" in "微分与积分"

/-- 实连续函数在有向区间上可积。 -/
TheoremDoc Continuous.intervalIntegrable as "Continuous.intervalIntegrable" in "微分与积分"
NewTheorem intervalIntegral.integral_add_adjacent_intervals Continuous.intervalIntegrable
