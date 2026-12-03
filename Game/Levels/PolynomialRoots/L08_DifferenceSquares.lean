import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 8
Title "挑战：平方差的整数根"
Introduction "将平方差在 x 处求值，分解成两个一次因子并恢复符号。\n\n结论描述取值点的可能性。特别留意平方等式可能留下两个符号。 需要回看相关练习时，可打开[根表中的根数上界](../polynomialroots/7)。"

Statement (a x : ℤ) : ((X^2 - C (a^2)) : ℤ[X]).IsRoot x ↔ x=a ∨ x = -a := by
  change (X^2-C (a^2)).eval x = 0 ↔ _
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  have factors : x^2-a^2=(x-a)*(x+a) := by ring
  rw [factors, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

Conclusion "多项式因式分解解释了平方根的两种符号。"

/-- 求值保留多项式相减。 -/
TheoremDoc Polynomial.eval_sub as "Polynomial.eval_sub" in "多项式"

/-- 先取幂再求值等于先求值再取幂。 -/
TheoremDoc Polynomial.eval_pow as "Polynomial.eval_pow" in "多项式"
NewTheorem Polynomial.eval_sub Polynomial.eval_pow
