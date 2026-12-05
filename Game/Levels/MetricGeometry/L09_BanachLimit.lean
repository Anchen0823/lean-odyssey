import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 9
Title "挑战：所有初值收敛到同一不动点"
Introduction "导航系统准备进行最终验收。工程师不仅希望证明不动点唯一，还要求实际存在一个不动点，并且从任意初始位置反复修正都能到达它的极限。\n\n这是独立综合挑战，题面给出了非空完备度量空间与严格压缩条件。请构造所要求的唯一存在证明，其中必须同时包含不动点性质和全局收敛性质。"

Statement {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) : ∃! x : α, Function.IsFixedPt f x ∧ ∀ y, Tendsto (fun n : ℕ => f^[n] y) atTop (𝓝 x) := by
  refine ⟨hf.fixedPoint f, ⟨hf.fixedPoint_isFixedPt, fun y => hf.tendsto_iterate_fixedPoint y⟩, ?_⟩
  intro x hx
  exact hf.fixedPoint_unique hx.1

Conclusion "Banach 不动点定理将存在性、唯一性与迭代收敛联系起来。非空性提供起点，完备性保证相关 Cauchy 序列具有极限，严格压缩则提供误差下降与唯一性。"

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
