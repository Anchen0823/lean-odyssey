import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 7
Title "根表中的根数上界"
Introduction "使用带重数的根表，把已知次数上界传给根的个数。\n\n相关练习：[验算两个给定的根](../polynomialroots/6)。"

Statement (p : ℤ[X]) (d : ℕ) (bound : p.natDegree ≤ d) : p.roots.card ≤ d := by
  Hint "roots 是多重集，card 统计重复根出现的次数。"
  Hint (hidden := true) "将 Polynomial.card_roots' p 与 bound 连接起来。 输入 `exact le_trans (Polynomial.card_roots' p) bound`。"
  exact le_trans (Polynomial.card_roots' p) bound

Conclusion "一个非零多项式的次数为其根数提供预算。"

/-- 按重数计数的根不超过自然数表示的次数。 -/
TheoremDoc Polynomial.card_roots' as "Polynomial.card_roots'" in "多项式"
NewTheorem Polynomial.card_roots'
