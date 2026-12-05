import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 1
Title "用两段路控制剩余距离"
Introduction "已知三点间的距离，从三角不等式为两段距离之差给出上界。\n\n相关练习：[沿着复合逆向选择两个半径](../continuity/6)、[经过中间点](../distance/7)。"

Statement {α : Type*} [MetricSpace α] (x y z : α) : dist x z - dist y z ≤ dist x y := by
  Hint "把被减项移到不等式右侧。输入 `linarith [dist_triangle x y z]`。"
  Hint (hidden := true) "dist_triangle x y z 给出需要的中转点 y。"
  linarith [dist_triangle x y z]

Conclusion "点可以来自任意度量空间。"
