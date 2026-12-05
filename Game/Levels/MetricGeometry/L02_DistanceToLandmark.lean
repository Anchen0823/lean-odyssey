import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 2
Title "到固定地标的距离变化"
Introduction "用两个点之间的距离控制它们距同一地标的距离差。\n\n相关练习：[用两段路控制剩余距离](../metricgeometry/1)。"

Statement {α : Type*} [MetricSpace α] (x y z : α) : |dist x z - dist y z| ≤ dist x y := by
  Hint "绝对值的两个方向对应两条经过另一点的路径。"
  Hint (hidden := true) "用 abs_dist_sub_le，或分开证明两条界。 输入 `exact abs_dist_sub_le x y z`。"
  exact abs_dist_sub_le x y z

Conclusion "距离函数本身不会放大输入点的位置误差。"

/-- 到同一地标的距离变化不超过两点间的距离。 -/
TheoremDoc abs_dist_sub_le as "abs_dist_sub_le" in "度量与连续性"
NewTheorem abs_dist_sub_le
