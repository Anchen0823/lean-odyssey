import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 3
Title "读出线性因子的根"
Introduction "将根的定义改写成一次减法为零，并核对等式的方向。\n\n相关练习：[求值保持乘法](../polynomialroots/2)。"

Statement (a b : ℤ) : (X - C a).IsRoot b ↔ b = a := by
  Hint "把 X-C a 在 b 处的值写成 b-a。输入 `simp [Polynomial.IsRoot, sub_eq_zero]`。"
  Hint (hidden := true) "用 simp [Polynomial.IsRoot] 展开求值；整数差为零当且仅当两数相等。"
  simp [Polynomial.IsRoot, sub_eq_zero]

Conclusion "一次因子记录了唯一使它为零的代入值。"

/-- X-C a 的一个根必须等于 a。 -/
TheoremDoc Polynomial.root_X_sub_C as "Polynomial.root_X_sub_C" in "多项式"
NewTheorem Polynomial.root_X_sub_C

/-- a 是多项式 p 的根，即 p 在 a 处求值为零。 -/
DefinitionDoc Polynomial.IsRoot as "Polynomial.IsRoot" in "多项式与插值"
NewDefinition Polynomial.IsRoot
