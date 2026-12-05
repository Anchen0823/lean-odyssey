import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 2
Title "到固定地标的距离变化"
Introduction "两艘船分别位于 x 和 y，都测量到同一地标 z 的距离。导航员希望判断这两个读数的差会不会比两艘船本身的距离更大。\n\n这是反三角不等式在一般度量空间中的形式。距离读数可能向任一方向变化，因此使用绝对值衡量变化大小。"

Statement {α : Type*} [MetricSpace α] (x y z : α) : |dist x z - dist y z| ≤ dist x y := by
  Hint "绝对值界可由两种方向的三角不等式推出；Mathlib 已提供对应的定理。"
  Hint (hidden := true) "`exact abs_dist_sub_le x y z`。"
  exact abs_dist_sub_le x y z

Conclusion "到固定地标的距离函数不会放大位置误差。它是一个 1-Lipschitz 函数，这一性质也能用来建立连续性。"

/-- 到同一地标的距离变化不超过两点间的距离。 -/
TheoremDoc abs_dist_sub_le as "abs_dist_sub_le" in "度量与连续性"
NewTheorem abs_dist_sub_le
