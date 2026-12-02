import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 4
Title "固定和时的下界"
Introduction "x 与 y 的和为 1。通过代换把二元问题化成一元问题。"

Statement (x y : ℝ) (hs : x + y = 1) : (1 : ℝ) / 2 ≤ x ^ 2 + y ^ 2 := by
  Hint "先写出 y 等于什么，再考虑 x 偏离一半的平方。"
  Hint (hidden := true) "先用 linarith 得到 y = 1 - x，代换后考虑 (x - 1/2)²。"
  have hy : y = 1 - x := by linarith
  rw [hy]
  nlinarith [sq_nonneg (x - 1 / 2)]

Conclusion "代换让约束直接进入目标，平方非负给出最小值。"

NewTactic linarith rw
