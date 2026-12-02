import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace OdysseyTest.Algebra

/-- 读懂平方非负 -/
theorem square (x : ℝ) : 0 ≤ (x - 1) ^ 2 := by
  positivity

/-- 平方差了多少 -/
theorem expand (a b : ℝ) : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by
  ring_nf

/-- 从平方读出不等式 -/
theorem twoAB (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (b - a)]

/-- 固定和时的下界 -/
theorem fixedSum (x y : ℝ) (hs : x + y = 1) : (1 : ℝ) / 2 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y), congrArg (fun t : ℝ => t ^ 2) hs]

/-- 什么时候刚好相等 -/
theorem equality (x y : ℝ) : (x - y) ^ 2 = 0 ↔ x = y := by
  simp [sq_eq_zero_iff, sub_eq_zero]

/-- 变化题：偏离中点的代价 -/
theorem distance (x m : ℝ) : 2 * x * m - m ^ 2 ≤ x ^ 2 := by
  nlinarith [sq_nonneg (m - x)]

end OdysseyTest.Algebra
