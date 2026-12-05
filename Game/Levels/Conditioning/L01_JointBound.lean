import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 1
Title "交事件的概率上限"
Introduction "气象站同时记录故障与报警。调度员想先确认，两件事同时发生的概率不会超过其中一件事发生的概率。\n\n在有限概率模型中，`a ∩ b` 包含的每个结果都属于 b。由于所有样本权重非负，扩大求和范围不会减小概率。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) : P.mass (a ∩ b) ≤ P.mass b := by
  Hint "先找出交集到右侧集合的包含证明。再使用非负有限和的单调性。"
  Hint (hidden := true) "使用 `Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => P.nonneg i)`。"
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => P.nonneg i)

Conclusion "交事件的概率不超过任意一个边缘事件的概率。下一关将用这一上界说明条件概率为什么不超过 1。"

/-- 交集中的元素必属于右侧事件。 -/
TheoremDoc Finset.inter_subset_right as "Finset.inter_subset_right" in "有限概率与耦合"
NewTheorem Finset.inter_subset_right
