import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 1
Title "读懂平方非负"
Introduction "代数大陆的测量师要校准仪器。读数是 x，标准值是 1。偏差可能为负，但偏差的平方不会为负。\n\n`sq_nonneg` 适用于任意实数，包括由减法等运算组成的表达式。"

Statement (x : ℝ) : 0 ≤ (x - 1) ^ 2 := by
  Hint "目标中平方的底数是 x - 1，而不是 x。查看 `sq_nonneg` 的参数。"
  Hint (hidden := true) "`exact sq_nonneg (x - 1)` 可以证明目标。"
  exact sq_nonneg (x - 1)

Conclusion "第一条误差规律记录完毕。下一关要学习怎样从展开的代数式中认出一个平方。"

NewTheorem sq_nonneg
