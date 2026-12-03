import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 1
Title "常量的期望"
Introduction "把常数提到有限和外，用总权重为一化简。\n\n相关练习：[比较两枚偏币](../finiteevents/7)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (c : ℝ) : P.mean (fun _ => c) = c := by
  Hint "常数 c 对每个样本点相同。输入 `simp only [FiniteLaw.mean, ← Finset.sum_mul, P.total, one_mul]`。"
  Hint (hidden := true) "可以反向使用 Finset.sum_mul。"
  simp only [FiniteLaw.mean, ← Finset.sum_mul, P.total, one_mul]

Conclusion "期望保持常数。"

/-- 按样本概率对实数值收益求加权和。 -/
DefinitionDoc Odyssey.FiniteLaw.mean as "Odyssey.FiniteLaw.mean" in "概率与统计"

/-- 把右侧的同一因子移入或移出有限和。 -/
TheoremDoc Finset.sum_mul as "Finset.sum_mul" in "期望与协方差"
NewDefinition Odyssey.FiniteLaw.mean
NewTheorem Finset.sum_mul
