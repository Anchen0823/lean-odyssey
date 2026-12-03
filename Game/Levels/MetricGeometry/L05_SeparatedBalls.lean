import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 5
Title "两个开球不能重叠"
Introduction "当半径和不超过中心距离时，用三角不等式排除公共点。\n\n相关练习：[在球内再放一个球](../metricgeometry/4)。"

Statement {α : Type*} [MetricSpace α] (x y : α) (r s : ℝ) (h : r+s ≤ dist x y) : Disjoint (Metric.ball x r) (Metric.ball y s) := by
  Hint "若有公共点，绕经它的两段路都严格小于对应半径。输入 `apply Set.disjoint_left.mpr`。"
  Hint (hidden := true) "注意球成员给出的是点到中心的距离。"
  apply Set.disjoint_left.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro z hx hy`。"
  intro z hx hy
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have first := Metric.mem_ball.mp {hx}`。"
  have first := Metric.mem_ball.mp hx
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have second := Metric.mem_ball.mp {hy}`。"
  have second := Metric.mem_ball.mp hy
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have tri := dist_triangle x {z} y`。"
  have tri := dist_triangle x z y
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [dist_comm x {z}] at {tri}`。"
  rw [dist_comm x z] at tri
  Hint (strict := true) "把当前目标与已有的线性等式、不等式一起比较。若额外提供了事实，放在方括号内。输入 `linarith`。"
  linarith

Conclusion "用开球时，半径和恰好等于中心距离也足以得到不相交。"

/-- 以相同中转点的两段距离控制直达距离。 -/
TheoremDoc dist_triangle_left as "dist_triangle_left" in "度量与连续性"
NewTheorem dist_triangle_left
