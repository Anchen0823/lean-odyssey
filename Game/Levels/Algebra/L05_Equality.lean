import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 5
Title "什么时候刚好相等"
Introduction "用双向证明刻画平方为零的条件。"

Statement (x y : ℝ) : (x - y) ^ 2 = 0 ↔ x = y := by
  Hint "从平方为零得到底数为零，再使用减法与等式的关系。"
  Hint (hidden := true) "正向结合 sq_eq_zero_iff.mp 与 sub_eq_zero.mp。"
  constructor
  · intro h
    exact sub_eq_zero.mp ((sq_eq_zero_iff).mp h)
  · intro h
    rw [h]
    ring

Conclusion "等号条件给出唯一可能的相对位置。"

NewTheorem sq_eq_zero_iff sub_eq_zero
