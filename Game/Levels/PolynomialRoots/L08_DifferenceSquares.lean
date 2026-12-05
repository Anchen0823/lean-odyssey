import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 8
Title "挑战：平方差的整数根"
Introduction "维修记录中出现一个平方差多项式 X² - C(a²)。工程师需要准确刻画哪些整数 x 会使它的值为零。\n\n这是独立挑战。请证明根条件等价于 x = a 或 x = -a。"

Statement (a x : ℤ) : ((X^2 - C (a^2)) : ℤ[X]).IsRoot x ↔ x=a ∨ x = -a := by
  change (X^2-C (a^2)).eval x = 0 ↔ _
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  have factors : x^2-a^2=(x-a)*(x+a) := by ring
  rw [factors, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

Conclusion "在整数中，x² - a² = (x - a)(x + a)。零积判据将平方差的根分成两种符号；当 a = 0 时，这两个候选重合。"

/-- 求值保留多项式相减。 -/
TheoremDoc Polynomial.eval_sub as "Polynomial.eval_sub" in "多项式"

/-- 先取幂再求值等于先求值再取幂。 -/
TheoremDoc Polynomial.eval_pow as "Polynomial.eval_pow" in "多项式"
NewTheorem Polynomial.eval_sub Polynomial.eval_pow
