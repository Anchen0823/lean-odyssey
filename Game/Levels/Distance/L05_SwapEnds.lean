import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 5
Title "交换端点"
Introduction "测量员从 x 到 y 记录了一次距离，另一人反向测量。他们的有符号差相反，但实际距离相同。\n\n比较 x - y 和 y - x：一个恰好是另一个的相反数。利用绝对值不受整体取反影响这一性质。"

Statement (x y : ℝ) : |x - y| = |y - x| := by
  Hint "利用 `abs_neg` 让绝对值内部出现相反数，再用 `neg_sub` 调换减法顺序。"
  Hint (hidden := true) "试用 `rw [← abs_neg (y - x), neg_sub]`。"
  rw [← abs_neg (y - x), neg_sub]

Conclusion "距离具有对称性，即使带符号的差没有这种对称性。之后用三角不等式比较不同路线时，交换端点有时能让已知条件与目标匹配。"

/-- 整体取反不会改变绝对值。 -/
TheoremDoc abs_neg as "abs_neg" in "绝对值与距离"
/-- 两数之差取反等于交换相减顺序。 -/
TheoremDoc neg_sub as "neg_sub" in "绝对值与距离"
NewTheorem abs_neg neg_sub
