import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 3
Title "读出线性因子的根"
Introduction "测量站发现一次因子 X - C a，并想确定在哪个整数 b 处读数恰好为零。\n\n`p.IsRoot b` 表示 `p.eval b = 0`。先将根的条件展开，再把一次多项式求值为 b - a，最后比较差为零与相等的关系。"

Statement (a b : ℤ) : (X - C a).IsRoot b ↔ b = a := by
  Hint "展开 `Polynomial.IsRoot` 后，左边的求值等于 b - a。"
  Hint (hidden := true) "用 `simp [Polynomial.IsRoot, sub_eq_zero]` 同时处理求值与差为零的条件。"
  simp [Polynomial.IsRoot, sub_eq_zero]

Conclusion "一次因子 X - C a 只在 a 处为零。根的定义将多项式对象上的问题转化为系数环里的等式。"

/-- X-C a 的一个根必须等于 a。 -/
TheoremDoc Polynomial.root_X_sub_C as "Polynomial.root_X_sub_C" in "多项式"
NewTheorem Polynomial.root_X_sub_C

/-- a 是多项式 p 的根，即 p 在 a 处求值为零。 -/
DefinitionDoc Polynomial.IsRoot as "Polynomial.IsRoot" in "多项式与插值"
NewDefinition Polynomial.IsRoot
