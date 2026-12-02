import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OdysseyTest.Modes

theorem manual (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  apply sub_nonneg.mp
  have he : a ^ 2 + b ^ 2 - 2 * a * b = (b - a) ^ 2 := by ring
  rw [he]
  exact sq_nonneg (b - a)

theorem engineering (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h := sq_nonneg (a - b)
  nlinarith

theorem challenge (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (b - a)]

end OdysseyTest.Modes
