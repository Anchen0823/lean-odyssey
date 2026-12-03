import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 6
Title "合并两项误差"
Introduction "把两个独立的误差界用于总误差。\n\n相关练习：[交换端点](../distance/5)。"

Statement (x y r s : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ s) : |x + y| ≤ r + s := by
  Hint "先界住 |x + y|，再把 |x| 与 |y| 各自换成上界。"
  Hint (hidden := true) "abs_add_le x y 后可接 add_le_add hx hy。 输入 `exact le_trans (abs_add_le x y) (add_le_add hx hy)`。"
  exact le_trans (abs_add_le x y) (add_le_add hx hy)

Conclusion "误差的和可能抵消；两项上界的和始终有效。"

/-- 和的绝对值至多是各项绝对值之和。 -/
TheoremDoc abs_add_le as "abs_add_le" in "序与不等式"
/-- 把两个同向不等式逐项相加。 -/
TheoremDoc add_le_add as "add_le_add" in "序与不等式"
/-- 连接 a ≤ b 与 b ≤ c。 -/
TheoremDoc le_trans as "le_trans" in "序与不等式"
NewTheorem abs_add_le add_le_add le_trans
