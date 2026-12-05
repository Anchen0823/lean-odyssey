import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 4
Title "扩大事件"
Introduction "调度员把警报范围从事件 s 扩大到事件 t，并保证 s ⊆ t。他想知道扩大范围后，警报出现的概率会不会下降。\n\n每个新增样本点的权重都非负，所以较大事件的权重和至少等于较小事件。关键不仅是包含关系，还包括 P 的非负性字段。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) {s t : Finset Ω} (h : s ⊆ t) : P.mass s ≤ P.mass t := by
  Hint "使用 `Finset.sum_le_sum_of_subset_of_nonneg`，它需要包含关系及新增项的非负性。"
  Hint (hidden := true) "包含关系由 h 提供；非负性可用 `fun i _ _ => P.nonneg i` 给出。"
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => P.nonneg i)

Conclusion "概率对事件包含关系保持单调。用非负权重求和时可以直接比较两个集合的大小关系；若允许负权重，这个推理就不再可靠。"

/-- 增加非负项的有限和不会减少。 -/
TheoremDoc Finset.sum_le_sum_of_subset_of_nonneg as "Finset.sum_le_sum_of_subset_of_nonneg" in "有限概率与耦合"

/-- 每个样本点的权重非负。 -/
TheoremDoc Odyssey.FiniteLaw.nonneg as "Odyssey.FiniteLaw.nonneg" in "有限概率与耦合"
NewTheorem Finset.sum_le_sum_of_subset_of_nonneg Odyssey.FiniteLaw.nonneg
