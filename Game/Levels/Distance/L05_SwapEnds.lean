import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Distance"
Level 5
Title "交换端点"
Introduction "解释为什么从哪个端点开始测量都得到同一个距离。\n\n相关练习：[把误差区间移到中心](../distance/4)。"

Statement (x y : ℝ) : |x - y| = |y - x| := by
  Hint "将一个差写成另一个差的相反数。输入 `rw [← abs_neg (y - x), neg_sub]`。"
  Hint (hidden := true) "neg_sub 能把 -(y-x) 改写为 x-y。"
  rw [← abs_neg (y - x), neg_sub]

Conclusion "带符号的差会变号，距离保持不变。"

/-- 整体取反不会改变绝对值。 -/
TheoremDoc abs_neg as "abs_neg" in "序与不等式"
/-- 两数之差取反等于交换相减顺序。 -/
TheoremDoc neg_sub as "neg_sub" in "序与不等式"
NewTheorem abs_neg neg_sub
