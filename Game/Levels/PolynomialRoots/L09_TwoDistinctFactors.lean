import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 9
Title "挑战：逐个提取两个不同根"
Introduction "档案员掌握了同一个多项式 p 的两个不同根 a、b，希望同时提取它们对应的一次因子。\n\n这是独立综合挑战。已知两个根以及 b ≠ a，请证明题面中的两个一次因子的乘积整除 p。"

Statement (p : ℤ[X]) (a b : ℤ) (ha : p.IsRoot a) (hb : p.IsRoot b) (different : b ≠ a) : (X - C a)*(X - C b) ∣ p := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have rootQ : q.IsRoot b := (Polynomial.root_mul.mp hb).resolve_left (fun h => different (Eq.symm (root_X_sub_C.mp h)))
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr rootQ
  exact ⟨r, by rw [hr, mul_assoc]⟩

Conclusion "提取第一个因子后，第二个根不能来自该因子，因为两根不同，所以必须是剩余商多项式的根。由此可以继续提取第二个因子。"

/-- 固定因子顺序时可以改变乘法括号。 -/
TheoremDoc mul_assoc as "mul_assoc" in "多项式"
/-- 若 u 整除 v，则同时左乘同一因子后仍然整除。 -/
TheoremDoc mul_dvd_mul_left as "mul_dvd_mul_left" in "多项式"
NewTheorem mul_assoc mul_dvd_mul_left
