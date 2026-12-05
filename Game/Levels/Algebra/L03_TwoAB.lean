import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 3
Title "从平方读出不等式"
Introduction "找到一个非负平方，控制乘积和平方和的大小。\n\n有时要先给 Lean 一条中间事实。`have h := sq_nonneg a` 会把 a 的平方非负记录为 h，目标仍留在原处。再输入 `nlinarith [h]` 可让 Lean 用 h 和已有不等式来比较多项式。这里要自己选平方的底数。\n\n相关练习：[平方差了多少](../algebra/2)。"

Statement (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  Hint "两边之差与上关的完全平方相同。"
  Hint (hidden := true) "写出 `have h := sq_nonneg (a - b)`，观察新的局部假设。"
  have h := sq_nonneg (a - b)
  Hint "现在 {h} 已出现在左侧。输入 `nlinarith [{h}]`，让 Lean 用这条平方非负的事实比较两边。"
  nlinarith [h]

Conclusion "把数学信息作为引理交给 nlinarith，再由它完成代数整理。"

NewTactic «have» nlinarith
