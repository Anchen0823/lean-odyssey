import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 1
Title "把数代入一次多项式"
Introduction "辨认多项式里的常数嵌入 C 和不定元 X，再把 x 代入。\n\n相关练习：[平方差了多少](../algebra/2)。"

Statement (a b x : ℤ) : (C a * X + C b).eval x = a*x+b := by
  Hint "先展开求值的加法，再计算常数项和 X 的值。输入 `simp`。"
  Hint (hidden := true) "simp 可以利用求值的加法、乘法、常数和不定元规则。"
  simp

Conclusion "多项式含有不定元，求值后得到系数环里的元素。"

/-- Polynomial.eval 把不定元替换为系数环中的一个元素。 -/
DefinitionDoc Polynomial.eval as "Polynomial.eval" in "多项式与插值"

/-- 表示系数环上的不定元。 -/
DefinitionDoc Polynomial.X as "Polynomial.X" in "多项式与插值"

/-- 把一个系数嵌入为常数多项式。 -/
DefinitionDoc Polynomial.C as "Polynomial.C" in "多项式与插值"

/-- 不定元的求值给出代入的数。 -/
TheoremDoc Polynomial.eval_X as "Polynomial.eval_X" in "多项式"

/-- 常数多项式的求值仍是该常数。 -/
TheoremDoc Polynomial.eval_C as "Polynomial.eval_C" in "多项式"
NewDefinition Polynomial.eval Polynomial.X Polynomial.C
NewTheorem Polynomial.eval_X Polynomial.eval_C
