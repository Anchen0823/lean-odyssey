import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 1
Title "用两段路控制剩余距离"
Introduction "分析之海的导航员比较经过中转点 y 的航线与直接抵达地标 z 的航线。如今位置不再局限于实数轴，而是任意度量空间 α。\n\n`dist x y` 表示两点之间的实数距离。度量空间的三角不等式保证直达距离不会超过经过第三点的两段距离之和。"

Statement {α : Type*} [MetricSpace α] (x y z : α) : dist x z - dist y z ≤ dist x y := by
  Hint "使用 `dist_triangle x y z`，比较其右侧与当前不等式。"
  Hint (hidden := true) "`linarith [dist_triangle x y z]` 可以完成移项。"
  linarith [dist_triangle x y z]

Conclusion "三角不等式可以重新整理成两段距离之差的上界。这种误差估计不依赖坐标表示，适用于任意度量空间。"
