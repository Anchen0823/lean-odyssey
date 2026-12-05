import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 5
Title "两个开球不能重叠"
Introduction "两座补给站各自划出开球形的服务区域。绘图师知道两个半径之和不超过两站的中心距离，希望证明两个服务区域没有公共点。\n\n如果存在公共点 z，它到两个中心的距离都会严格小于各自半径。经 z 的两段距离之和便与给定的中心距离下界冲突。"

Statement {α : Type*} [MetricSpace α] (x y : α) (r s : ℝ) (h : r+s ≤ dist x y) : Disjoint (Metric.ball x r) (Metric.ball y s) := by
  Hint "用 `apply Set.disjoint_left.mpr`，引入公共点及两份球成员证明。"
  Hint (hidden := true) "分别用 `Metric.mem_ball.mp` 取得距离界，再将 `dist_triangle x z y` 中的 dist x z 用 `dist_comm` 改成 dist z x，使用 `linarith`。"
  apply Set.disjoint_left.mpr
  intro z hx hy
  have first := Metric.mem_ball.mp hx
  have second := Metric.mem_ball.mp hy
  have tri := dist_triangle x z y
  rw [dist_comm x z] at tri
  linarith

Conclusion "即使半径之和恰好等于中心距离，两个开球也不相交，因为开球不包含边界。换成闭球时，这个边界情形就需要另行讨论。"

/-- 以相同中转点的两段距离控制直达距离。 -/
TheoremDoc dist_triangle_left as "dist_triangle_left" in "度量与连续性"
NewTheorem dist_triangle_left
