import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 3
Title "从平方读出不等式"
Introduction "找到一个非负平方，控制乘积和平方和的大小。"

Statement (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  Hint "两边之差与上关的完全平方相同。"
  Hint (hidden := true) "写出 `have h := sq_nonneg (a - b)`，观察新的局部假设。"
  have h := sq_nonneg (a - b)
  Hint "将目标和 {h} 的多项式项移到同一边比较。"
  nlinarith [h]

Conclusion "把数学信息作为引理交给 nlinarith，再由它完成代数整理。"

NewTactic «have» nlinarith
