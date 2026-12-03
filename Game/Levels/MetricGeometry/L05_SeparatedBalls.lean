import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 5
Title "两个开球不能重叠"
Introduction "当半径和不超过中心距离时，用三角不等式排除公共点。"

Statement {α : Type*} [MetricSpace α] (x y : α) (r s : ℝ) (h : r+s ≤ dist x y) : Disjoint (Metric.ball x r) (Metric.ball y s) := by
  Hint "若有公共点，绕经它的两段路都严格小于对应半径。"
  Hint (hidden := true) "注意球成员给出的是点到中心的距离。"
  apply Set.disjoint_left.mpr
  intro z hx hy
  have first := Metric.mem_ball.mp hx
  have second := Metric.mem_ball.mp hy
  have tri := dist_triangle x z y
  rw [dist_comm x z] at tri
  linarith

Conclusion "用开球时，半径和恰好等于中心距离也足以得到不相交。"

/-- 以相同中转点的两段距离控制直达距离。 -/
TheoremDoc dist_triangle_left as "dist_triangle_left" in "度量与连续性"
NewTheorem dist_triangle_left
