import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 7
Title "方差的符号"
Introduction "从平方偏差定义推出任何有限分布的方差都非负。\n\n相关练习：[计算两种结果的收益](../expectation/6)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : 0 ≤ P.variance X := by
  Hint "每一项是非负权重与平方的积。"
  Hint (hidden := true) "使用 Finset.sum_nonneg 与 sq_nonneg。 输入 `exact Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _))`。"
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _))

Conclusion "方差测量的是相对均值的平方偏差。"

/-- 相对均值的平方偏差的期望。 -/
DefinitionDoc Odyssey.FiniteLaw.variance as "Odyssey.FiniteLaw.variance" in "概率与统计"

/-- 由各项非负推出和非负。 -/
TheoremDoc Finset.sum_nonneg as "Finset.sum_nonneg" in "期望与协方差"

/-- 两个非负实数的积非负。 -/
TheoremDoc mul_nonneg as "mul_nonneg" in "期望与协方差"
NewDefinition Odyssey.FiniteLaw.variance
NewTheorem Finset.sum_nonneg mul_nonneg
