import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 2
Title "求值保持乘法"
Introduction "用求值把多项式环里的乘积转到整数乘积。\n\n相关练习：[把数代入一次多项式](../polynomialroots/1)。"

Statement (p q : ℤ[X]) (a : ℤ) : (p*q).eval a = p.eval a * q.eval a := by
  Hint "把 a 固定后，求值是一个保持环运算的映射。输入 `exact eval_mul`。"
  Hint (hidden := true) "用 eval_mul。"
  exact eval_mul

Conclusion "这个性质会把关于根的命题转成整数上的零积问题。"

/-- 对乘积求值等于两个值的乘积。 -/
TheoremDoc Polynomial.eval_mul as "Polynomial.eval_mul" in "多项式"
NewTheorem Polynomial.eval_mul
