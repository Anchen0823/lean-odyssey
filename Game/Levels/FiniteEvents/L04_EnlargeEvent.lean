import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 4
Title "扩大事件"
Introduction "从包含关系与各点权重非负推出概率的单调性。\n\n相关练习：[读取单点事件](../finiteevents/3)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) {s t : Finset Ω} (h : s ⊆ t) : P.mass s ≤ P.mass t := by
  Hint "扩大事件新增的每个权重都非负。"
  Hint (hidden := true) "使用 Finset.sum_le_sum_of_subset_of_nonneg。 输入 `exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => P.nonneg i)`。"
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => P.nonneg i)

Conclusion "比较事件时无需列出所有结果。"

/-- 增加非负项的有限和不会减少。 -/
TheoremDoc Finset.sum_le_sum_of_subset_of_nonneg as "Finset.sum_le_sum_of_subset_of_nonneg" in "有限概率与耦合"

/-- 每个样本点的权重非负。 -/
TheoremDoc Odyssey.FiniteLaw.nonneg as "Odyssey.FiniteLaw.nonneg" in "有限概率与耦合"
NewTheorem Finset.sum_le_sum_of_subset_of_nonneg Odyssey.FiniteLaw.nonneg
