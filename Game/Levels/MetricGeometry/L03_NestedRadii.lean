import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 3
Title "同中心球的包含"
Introduction "同一中心的球，半径增大后原来的点仍然在球内。\n\n相关练习：[到固定地标的距离变化](../metricgeometry/2)。"

Statement {α : Type*} [MetricSpace α] (x : α) (r s : ℝ) (hrs : r ≤ s) : Metric.ball x r ⊆ Metric.ball x s := by
  Hint "成员关系是一个严格的距离界。输入 `exact Metric.ball_subset_ball hrs`。"
  Hint (hidden := true) "从 dist y x < r 与 r ≤ s 传递得到结论。"
  exact Metric.ball_subset_ball hrs

Conclusion "对相同中心比较半径即可决定这种包含。"

/-- 用严格距离上界定义以给定点为中心的开球。 -/
DefinitionDoc Metric.ball as "Metric.ball" in "极限与微积分"

/-- 把开球成员条件写成距离不等式。 -/
TheoremDoc Metric.mem_ball as "Metric.mem_ball" in "度量与连续性"

/-- 同中心开球随半径增大而扩大。 -/
TheoremDoc Metric.ball_subset_ball as "Metric.ball_subset_ball" in "度量与连续性"
NewDefinition Metric.ball
NewTheorem Metric.mem_ball Metric.ball_subset_ball
