import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 1
Title "重合端点没有净面积"
Introduction "从有向区间积分出发，判断两个端点相同时的结果。\n\n相关练习：[可导性传递数列极限](../derivatives/7)。"

Statement (f : ℝ → ℝ) (a : ℝ) : (∫ x in a..a, f x) = 0 := by
  Hint "这一结论对任意实函数都成立。输入 `exact intervalIntegral.integral_same`。"
  Hint (hidden := true) "用 intervalIntegral.integral_same。"
  exact intervalIntegral.integral_same

Conclusion "区间两端相同时，定义中的两个方向彼此抵消。"

/-- 同一点之间的区间积分为零。 -/
TheoremDoc intervalIntegral.integral_same as "intervalIntegral.integral_same" in "微分与积分"
NewTheorem intervalIntegral.integral_same

/-- 区间积分默认使用的实数勒贝格测度。 -/
DefinitionDoc MeasureTheory.MeasureSpace.volume as "MeasureTheory.MeasureSpace.volume" in "极限与微积分"
NewDefinition MeasureTheory.MeasureSpace.volume
