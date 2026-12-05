import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 4
Title "乘积没有额外的根"
Introduction "两份公式相乘后产生了零读数。工程师想确定至少哪一份公式在该点为零。\n\n题面使用整数系数和整数代入值。求值保持乘法，而整数没有零因子，因此两个因子值的乘积为零等价于至少一个为零。"

Statement (p q : ℤ[X]) (a : ℤ) : (p*q).IsRoot a ↔ p.IsRoot a ∨ q.IsRoot a := by
  Hint "将两边的 `IsRoot` 展开，再使用 `eval_mul` 将乘积的求值拆开。"
  Hint (hidden := true) "`simp only [IsRoot, eval_mul, mul_eq_zero]` 将两边化为相同的析取。"
  simp only [IsRoot, eval_mul, mul_eq_zero]

Conclusion "这里用到的不是一般环中的任意乘法规则，而是无零因子性质。在存在零因子的环中，两个非零元素也可能相乘为零。"

/-- 在整环上，乘积的根属于至少一个因子。 -/
TheoremDoc Polynomial.root_mul as "Polynomial.root_mul" in "多项式"

/-- 在无零因子的环中，乘积为零当且仅当至少一个因子为零。 -/
TheoremDoc mul_eq_zero as "mul_eq_zero" in "多项式"
NewTheorem Polynomial.root_mul mul_eq_zero
