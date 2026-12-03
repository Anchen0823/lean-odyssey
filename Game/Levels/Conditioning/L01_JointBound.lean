import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 1
Title "交事件的概率上限"
Introduction "同时发生两个事件的概率至多等于条件事件的概率。\n\n相关练习：[比较两枚偏币](../finiteevents/7)、[指示函数的期望](../expectation/2)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) : P.mass (a ∩ b) ≤ P.mass b := by
  Hint "交集包含在右侧事件中。"
  Hint (hidden := true) "扩大求和时增加的是非负权重。 输入 `exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => P.nonneg i)`。"
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => P.nonneg i)

Conclusion "这给出了条件概率的分子上界。"

/-- 交集中的元素必属于右侧事件。 -/
TheoremDoc Finset.inter_subset_right as "Finset.inter_subset_right" in "有限概率与耦合"
NewTheorem Finset.inter_subset_right
