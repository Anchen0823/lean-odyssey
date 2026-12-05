import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 3
Title "同中心球的包含"
Introduction "绘图师以同一个地标 x 为中心绘制两片允许通航的区域。两者半径分别为 r、s，且 r ≤ s。\n\n`Metric.ball x r` 是所有到 x 的距离严格小于 r 的点组成的开球。要证明包含关系，只需将较小半径的严格距离界传递到较大半径。"

Statement {α : Type*} [MetricSpace α] (x : α) (r s : ℝ) (hrs : r ≤ s) : Metric.ball x r ⊆ Metric.ball x s := by
  Hint "展开开球成员条件，就能看到 dist y x < r；与 hrs 连接得到新的严格上界。"
  Hint (hidden := true) "`exact Metric.ball_subset_ball hrs`。"
  exact Metric.ball_subset_ball hrs

Conclusion "同中心开球随半径增大而扩大。这里不需要知道度量空间中有哪些具体坐标，也不需要额外假设半径为正。"

/-- 用严格距离上界定义以给定点为中心的开球。 -/
DefinitionDoc Metric.ball as "Metric.ball" in "极限与微积分"

/-- 把开球成员条件写成距离不等式。 -/
TheoremDoc Metric.mem_ball as "Metric.mem_ball" in "度量与连续性"

/-- 同中心开球随半径增大而扩大。 -/
TheoremDoc Metric.ball_subset_ball as "Metric.ball_subset_ball" in "度量与连续性"
NewDefinition Metric.ball
NewTheorem Metric.mem_ball Metric.ball_subset_ball
