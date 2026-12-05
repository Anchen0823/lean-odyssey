import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 5
Title "从根提取一次因子"
Introduction "档案员知道多项式 p 在 a 处为零，希望把对应的一次因子从 p 中提取出来。\n\n因式定理说明 p 在 a 有根，当且仅当 X - C a 整除 p。Lean 的整除证明本身就携带一个商多项式 q，以及 p = (X - C a)*q 的等式。"

Statement (p : ℤ[X]) (a : ℤ) (h : p.IsRoot a) : ∃ q, p = (X - C a)*q := by
  Hint "`Polynomial.dvd_iff_isRoot` 的右侧是根条件；现有 h 能通过哪个方向得到整除？"
  Hint (hidden := true) "`exact Polynomial.dvd_iff_isRoot.mpr h`；其整除结论按定义就是所需的存在命题。"
  exact Polynomial.dvd_iff_isRoot.mpr h

Conclusion "根不仅提供零值信息，还提供可用的因子分解。整除见证可以在后续证明中取出，继续研究剩余的商多项式。"

/-- X-C a 整除 p 当且仅当 a 是 p 的根。 -/
TheoremDoc Polynomial.dvd_iff_isRoot as "Polynomial.dvd_iff_isRoot" in "多项式"
NewTheorem Polynomial.dvd_iff_isRoot
