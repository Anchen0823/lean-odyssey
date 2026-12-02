import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 1
Title "读懂平方非负"
Introduction "将库定理 sq_nonneg 用于一个完整的表达式。"

Statement (x : ℝ) : 0 ≤ (x - 1) ^ 2 := by
  Hint "检查 sq_nonneg 的参数。平方底数可以包含减法。"
  Hint (hidden := true) "给 sq_nonneg 的唯一参数应是 x - 1。"
  exact sq_nonneg (x - 1)

Conclusion "定理可以作用于任意实数表达式。"

NewTheorem sq_nonneg
