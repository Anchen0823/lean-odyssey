import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 4
Title "乘积没有额外的根"
Introduction "利用整数没有零因子，说明乘积的根来自至少一个因子。\n\n相关练习：[读出线性因子的根](../polynomialroots/3)。"

Statement (p q : ℤ[X]) (a : ℤ) : (p*q).IsRoot a ↔ p.IsRoot a ∨ q.IsRoot a := by
  Hint "用 eval_mul 将问题转成整数乘积等于零。输入 `simp only [IsRoot, eval_mul, mul_eq_zero]`。"
  Hint (hidden := true) "乘积求值后的目标可以交给 mul_eq_zero。"
  simp only [IsRoot, eval_mul, mul_eq_zero]

Conclusion "这是整环假设在因式分解问题中的一次实际使用。"

/-- 在整环上，乘积的根属于至少一个因子。 -/
TheoremDoc Polynomial.root_mul as "Polynomial.root_mul" in "多项式"

/-- 在无零因子的环中，乘积为零当且仅当至少一个因子为零。 -/
TheoremDoc mul_eq_zero as "mul_eq_zero" in "多项式"
NewTheorem Polynomial.root_mul mul_eq_zero
