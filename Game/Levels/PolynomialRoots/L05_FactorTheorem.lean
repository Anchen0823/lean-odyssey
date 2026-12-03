import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 5
Title "从根提取一次因子"
Introduction "把因式定理的整除结论还原为一个未知商多项式的存在性。\n\n相关练习：[乘积没有额外的根](../polynomialroots/4)、[公因数整除和](../divisibility/2)。"

Statement (p : ℤ[X]) (a : ℤ) (h : p.IsRoot a) : ∃ q, p = (X - C a)*q := by
  Hint "X-C a 整除 p 的含义就是存在商 q。输入 `exact Polynomial.dvd_iff_isRoot.mpr h`。"
  Hint (hidden := true) "用 Polynomial.dvd_iff_isRoot.mpr h 得到带见证的整除证明。"
  exact Polynomial.dvd_iff_isRoot.mpr h

Conclusion "找到一个根后可以降阶处理剩余的商。"

/-- X-C a 整除 p 当且仅当 a 是 p 的根。 -/
TheoremDoc Polynomial.dvd_iff_isRoot as "Polynomial.dvd_iff_isRoot" in "多项式"
NewTheorem Polynomial.dvd_iff_isRoot
