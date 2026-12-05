import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 4
Title "在球内再放一个球"
Introduction "船只 y 已位于以 x 为中心、半径 r 的安全区域中。导航员想在 y 周围划出一个新的开球，保证其中任意一点都仍在原区域内。\n\n因为 y 到中心的距离严格小于 r，所以两者之间存在正的剩余空间。把这个剩余距离作为新球半径，再用三角不等式控制任意新点。"

Statement {α : Type*} [MetricSpace α] (x y : α) (r : ℝ) (hy : y ∈ Metric.ball x r) : ∃ ε > 0, Metric.ball y ε ⊆ Metric.ball x r := by
  Hint "`Metric.mem_ball.mp hy` 给出 y 到 x 的严格距离界。选择 `r-dist y x` 作为 ε，并证明它为正。"
  Hint (hidden := true) "用 `refine ⟨r-dist y x, sub_pos.mpr inside, ?_⟩` 后，引入 z、hz，展开成员条件，利用 `dist_triangle z y x` 和 `linarith`。"
  have inside := Metric.mem_ball.mp hy
  refine ⟨r-dist y x, sub_pos.mpr inside, ?_⟩
  intro z hz
  have small := Metric.mem_ball.mp hz
  apply Metric.mem_ball.mpr
  linarith [dist_triangle z y x]

Conclusion "每个开球内的点都有一个完全包含于原开球的邻域。这解释了为什么开球是开集，以及为什么严格小于的距离条件十分重要。"
