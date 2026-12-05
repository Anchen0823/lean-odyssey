import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 2
Title "求值保持乘法"
Introduction "工程师要核验两个公式相乘后的读数。他可以先在多项式环中计算乘积再代入 a，也可以分别代入 a 再将两个整数结果相乘。\n\n固定 a 后，求值保持环的运算，因此这两个过程得到同一结果。"

Statement (p q : ℤ[X]) (a : ℤ) : (p*q).eval a = p.eval a * q.eval a := by
  Hint "左边是乘积多项式的求值。找出求值保持乘法的定理。"
  Hint (hidden := true) "`exact eval_mul`，参数可以从目标推断。"
  exact eval_mul

Conclusion "求值保持乘法，把多项式因式分解与整数乘积联系起来。下一步就可以通过判断整数乘积是否为零研究根。"

/-- 对乘积求值等于两个值的乘积。 -/
TheoremDoc Polynomial.eval_mul as "Polynomial.eval_mul" in "多项式"
NewTheorem Polynomial.eval_mul
