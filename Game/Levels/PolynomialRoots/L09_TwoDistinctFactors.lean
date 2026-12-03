import Game.Metadata
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

World "PolynomialRoots"
Level 9
Title "挑战：逐个提取两个不同根"
Introduction "已知 a 与 b 是不同的根。提取第一个因子之后，证明第二个根仍落在商上。\n\n题面给出两个不同的根，最终的整除式中必须同时出现两个因子。 需要回看相关练习时，可打开[根表中的根数上界](../polynomialroots/7)。"

Statement (p : ℤ[X]) (a b : ℤ) (ha : p.IsRoot a) (hb : p.IsRoot b) (different : b ≠ a) : (X - C a)*(X - C b) ∣ p := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have rootQ : q.IsRoot b := (Polynomial.root_mul.mp hb).resolve_left (fun h => different (Eq.symm (root_X_sub_C.mp h)))
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr rootQ
  exact ⟨r, by rw [hr, mul_assoc]⟩

Conclusion "根必须不同才能排除 b 已经被第一个一次因子吸收。"

/-- 固定因子顺序时可以改变乘法括号。 -/
TheoremDoc mul_assoc as "mul_assoc" in "多项式"
/-- 若 u 整除 v，则同时左乘同一因子后仍然整除。 -/
TheoremDoc mul_dvd_mul_left as "mul_dvd_mul_left" in "多项式"
NewTheorem mul_assoc mul_dvd_mul_left
