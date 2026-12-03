import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 9
Title "挑战：所有初值收敛到同一不动点"
Introduction "在非空完备度量空间上构造不动点，并说明每个起点的迭代都会收敛到它。\n\n最终选出的点应保持不动，而且每个起点产生的迭代都趋近这个点。 需要回看相关练习时，可打开[压缩映射的不动点唯一](../metricgeometry/7)。"

Statement {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) : ∃! x : α, Function.IsFixedPt f x ∧ ∀ y, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x) := by
  refine ⟨hf.fixedPoint f, ⟨hf.fixedPoint_isFixedPt, fun y => hf.tendsto_iterate_fixedPoint y⟩, ?_⟩
  intro x hx
  exact hf.fixedPoint_unique hx.1

Conclusion "严格压缩、完备与非空三个条件共同支持从任意初值找到同一个解。"

/-- 映射在给定点的值等于该点。 -/
DefinitionDoc Function.IsFixedPt as "Function.IsFixedPt" in "极限与微积分"

/-- 在非空完备空间中选取压缩映射的不动点。 -/
DefinitionDoc ContractingWith.fixedPoint as "ContractingWith.fixedPoint" in "极限与微积分"

/-- 验证选定点是不动点。 -/
TheoremDoc ContractingWith.fixedPoint_isFixedPt as "ContractingWith.fixedPoint_isFixedPt" in "度量与连续性"

/-- 任意不动点都等于选定点。 -/
TheoremDoc ContractingWith.fixedPoint_unique as "ContractingWith.fixedPoint_unique" in "度量与连续性"

/-- 从任意起点迭代都趋于同一不动点。 -/
TheoremDoc ContractingWith.tendsto_iterate_fixedPoint as "ContractingWith.tendsto_iterate_fixedPoint" in "度量与连续性"
NewDefinition Function.IsFixedPt ContractingWith.fixedPoint
NewTheorem ContractingWith.fixedPoint_isFixedPt ContractingWith.fixedPoint_unique ContractingWith.tendsto_iterate_fixedPoint
