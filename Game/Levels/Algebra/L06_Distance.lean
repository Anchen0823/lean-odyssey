import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 6
Title "变化题：偏离中点的代价"
Introduction "识别平移后的同一个非负平方。\n\n相关练习：[什么时候刚好相等](../algebra/5)。"

Statement (x m : ℝ) : 2 * x * m - m ^ 2 ≤ x ^ 2 := by
  Hint "把包含 m 的两项移到右侧，看看可以组成哪一个平方。输入 `nlinarith [sq_nonneg (x - m)]`。"
  Hint (hidden := true) "考虑 sq_nonneg (x - m) 给出的不等式。"
  nlinarith [sq_nonneg (x - m)]

Conclusion "即使不等式写法不同，也可以用两边之差寻找平方。"
