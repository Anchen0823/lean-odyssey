import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 6
Title "验算两个给定的根"
Introduction "先从乘积找候选因子，再把每个线性因子译回坐标相等。\n\n相关练习：[从根提取一次因子](../polynomialroots/5)。"

Statement (a b x : ℤ) : ((X - C a)*(X - C b)).IsRoot x ↔ x = a ∨ x = b := by
  Hint "对两个线性因子分别使用它们的根判据。输入 `simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]`。"
  Hint (hidden := true) "将 IsRoot 展开后，使用整数的 mul_eq_zero。"
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]

Conclusion "即使 a = b，所有候选根仍被同一个析取式覆盖。"
