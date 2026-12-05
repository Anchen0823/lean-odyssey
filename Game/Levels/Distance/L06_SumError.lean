import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 6
Title "合并两项误差"
Introduction "两台仪器的有符号误差分别为 x、y，已知它们的大小不超过 r、s。最终读数包含两项误差之和。\n\n误差可能抵消，也可能同向叠加。为了给任何情形都成立的上界，先用三角不等式，再将两个已有的误差界相加。"

Statement (x y r s : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ s) : |x + y| ≤ r + s := by
  Hint "先建立 `|x + y| ≤ |x| + |y|`；然后用已有的 hx、hy 证明右侧不超过 r + s。"
  Hint (hidden := true) "`abs_add_le x y` 给第一步，`add_le_add hx hy` 给第二步，用 `le_trans` 连接。"
  exact le_trans (abs_add_le x y) (add_le_add hx hy)

Conclusion "总误差的大小最多是两项上界之和。这个结论不依赖两项误差同号，也不需要假设它们在概率意义下独立。"

/-- 和的绝对值至多是各项绝对值之和。 -/
TheoremDoc abs_add_le as "abs_add_le" in "序与不等式"
/-- 把两个同向不等式逐项相加。 -/
TheoremDoc add_le_add as "add_le_add" in "序与不等式"
/-- 连接 a ≤ b 与 b ≤ c。 -/
TheoremDoc le_trans as "le_trans" in "序与不等式"
NewTheorem abs_add_le add_le_add le_trans
