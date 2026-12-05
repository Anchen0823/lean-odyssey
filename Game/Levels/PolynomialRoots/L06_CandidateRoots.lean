import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 6
Title "验算两个给定的根"
Introduction "测量站找到两个一次因子的乘积。工程师不想试遍所有整数，只希望从公式本身读出全部可能的根。\n\n先将乘积为零拆为两个分支，再将每个一次因子的根条件换成关于 x 的等式。题面没有要求 a 与 b 不同。"

Statement (a b x : ℤ) : ((X - C a)*(X - C b)).IsRoot x ↔ x = a ∨ x = b := by
  Hint "展开根的定义与求值规则，得到两个整数差的乘积为零。"
  Hint (hidden := true) "尝试 `simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]`，将零积和差为零分别化简。"
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]

Conclusion "根的候选集合只有 a 与 b。如果 a = b，两个分支描述同一个根；根的位置和它的重数需要分别理解。"
