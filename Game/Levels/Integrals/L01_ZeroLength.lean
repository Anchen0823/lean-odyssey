import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 1
Title "重合端点没有净面积"
Introduction "分析之海的调度员开始记录沿航程累积的量。他使用 `∫ x in a..b, f x` 表示从 a 到 b 的有向区间积分。\n\n当起点与终点重合时，没有净累积量。这个结论对任意实值函数都成立，不需要额外的连续性假设。"

Statement (f : ℝ → ℝ) (a : ℝ) : (∫ x in a..a, f x) = 0 := by
  Hint "积分的上下端点都是 a，寻找专门处理重合端点的库定理。"
  Hint (hidden := true) "`exact intervalIntegral.integral_same`。"
  exact intervalIntegral.integral_same

Conclusion "有向积分在相同端点处等于零。它提供了以后分段积分和反向积分的基本边界情形。"

/-- 同一点之间的区间积分为零。 -/
TheoremDoc intervalIntegral.integral_same as "intervalIntegral.integral_same" in "微分与积分"
NewTheorem intervalIntegral.integral_same

/-- 区间积分默认使用的实数勒贝格测度。 -/
DefinitionDoc MeasureTheory.MeasureSpace.volume as "MeasureTheory.MeasureSpace.volume" in "极限与微积分"
NewDefinition MeasureTheory.MeasureSpace.volume
