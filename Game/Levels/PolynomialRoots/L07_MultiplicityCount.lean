import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 7
Title "根表中的根数上界"
Introduction "档案员要核对多项式的根表是否超出了次数预算。Lean 的 `p.roots` 是一个多重集，`p.roots.card` 将重复根也计入总数。\n\n`p.natDegree` 是自然数形式的次数。题面已知次数不超过 d，先使用根表基数不超过次数的库定理，再传递不等式。"

Statement (p : ℤ[X]) (d : ℕ) (bound : p.natDegree ≤ d) : p.roots.card ≤ d := by
  Hint "从 `Polynomial.card_roots' p` 得到根表基数不超过次数的估计，再观察 bound 的方向。"
  Hint (hidden := true) "`exact le_trans (Polynomial.card_roots' p) bound`。"
  exact le_trans (Polynomial.card_roots' p) bound

Conclusion "根数上界将次数限制转化为有限的信息预算。对非零多项式，带重数的根数不超过次数；Lean 对零多项式的根表另有约定。"

/-- 按重数计数的根不超过自然数表示的次数。 -/
TheoremDoc Polynomial.card_roots' as "Polynomial.card_roots'" in "多项式"
NewTheorem Polynomial.card_roots'
