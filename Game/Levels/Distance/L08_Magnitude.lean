import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 8
Title "绝对值会放大误差吗"
Introduction "仪器改为只显示读数的大小，不再显示正负。绘图师担心这一步转换会不会把原来的测量误差放大。\n\n已知 `|x - y| ≤ r`，要证明两个读数分别取绝对值后，它们之间的距离仍然不超过 r。这正是反三角不等式的一个应用。"

Statement (x y r : ℝ) (h : |x - y| ≤ r) : |(|x| - |y|)| ≤ r := by
  Hint "先将目标左边的两个绝对值之差与原始距离 |x - y| 比较，再使用 h。"
  Hint (hidden := true) "`abs_abs_sub_abs_le_abs_sub x y` 提供第一步，用 `le_trans` 接上 h。"
  exact le_trans (abs_abs_sub_abs_le_abs_sub x y) h

Conclusion "取绝对值不会放大实数之间的距离。这样的变换在分析中称为 1-Lipschitz；你也可以用同类距离估计来证明它的连续性。"

/-- 两个实数大小的变化不超过它们之间的距离。 -/
TheoremDoc abs_abs_sub_abs_le_abs_sub as "abs_abs_sub_abs_le_abs_sub" in "绝对值与距离"
NewTheorem abs_abs_sub_abs_le_abs_sub
