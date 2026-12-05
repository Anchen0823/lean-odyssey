import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 7
Title "方差的符号"
Introduction "仅知道平均收益还不够，调度员想衡量收益相对于均值的波动。`P.variance X` 在本课程中定义为平方偏差的期望，即各样本的权重乘以 `(X i - P.mean X)^2` 后求和。\n\n每个权重非负，每个平方也非负，因此每项乘积以及整个有限和都非负。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : 0 ≤ P.variance X := by
  Hint "使用 `Finset.sum_nonneg` 将总和非负化为每一项非负。找出乘积中的两个非负因子。"
  Hint (hidden := true) "逐项用 `mul_nonneg (P.nonneg i) (sq_nonneg _)`，组合为 `Finset.sum_nonneg` 所需的证明。"
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _))

Conclusion "方差描述的是平方偏差的平均值，所以不会为负。它与期望不同：即使平均收益相同，两个方案的波动程度也可能不同。"

/-- 相对均值的平方偏差的期望。 -/
DefinitionDoc Odyssey.FiniteLaw.variance as "Odyssey.FiniteLaw.variance" in "概率与统计"

/-- 由各项非负推出和非负。 -/
TheoremDoc Finset.sum_nonneg as "Finset.sum_nonneg" in "期望与协方差"

/-- 两个非负实数的积非负。 -/
TheoremDoc mul_nonneg as "mul_nonneg" in "期望与协方差"
NewDefinition Odyssey.FiniteLaw.variance
NewTheorem Finset.sum_nonneg mul_nonneg
