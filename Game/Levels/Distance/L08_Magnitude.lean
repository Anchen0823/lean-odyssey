import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 8
Title "绝对值会放大误差吗"
Introduction "将原变量的误差上界传给它们各自的大小。\n\n相关练习：[经过中间点](../distance/7)。"

Statement (x y r : ℝ) (h : |x - y| ≤ r) : |(|x| - |y|)| ≤ r := by
  Hint "反三角不等式将两个绝对值之差与原来的距离相联系。"
  Hint (hidden := true) "库引理 abs_abs_sub_abs_le_abs_sub x y 正好给出第一步比较。 输入 `exact le_trans (abs_abs_sub_abs_le_abs_sub x y) h`。"
  exact le_trans (abs_abs_sub_abs_le_abs_sub x y) h

Conclusion "取绝对值是一个不会放大实数距离的变换。"

/-- 两个实数大小的变化不超过它们之间的距离。 -/
TheoremDoc abs_abs_sub_abs_le_abs_sub as "abs_abs_sub_abs_le_abs_sub" in "序与不等式"
NewTheorem abs_abs_sub_abs_le_abs_sub
