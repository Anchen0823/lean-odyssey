import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

open Polynomial

namespace OdysseyTest.PolynomialRoots

/-- 把数代入一次多项式 -/
theorem evaluateAffine (a b x : ℤ) : (C a * X + C b).eval x = a*x+b := by
  rw [eval_add, eval_mul, eval_C, eval_X, eval_C]

/-- 求值保持乘法 -/
theorem factorEvaluation (p q : ℤ[X]) (a : ℤ) : (p*q).eval a = p.eval a * q.eval a := by
  exact map_mul (evalRingHom a) p q

/-- 读出线性因子的根 -/
theorem readRoot (a b : ℤ) : (X - C a).IsRoot b ↔ b = a := by
  exact root_X_sub_C.trans eq_comm

/-- 乘积没有额外的根 -/
theorem productRoots (p q : ℤ[X]) (a : ℤ) : (p*q).IsRoot a ↔ p.IsRoot a ∨ q.IsRoot a := by
  exact Polynomial.root_mul

/-- 从根提取一次因子 -/
theorem factorTheorem (p : ℤ[X]) (a : ℤ) (h : p.IsRoot a) : ∃ q, p = (X - C a)*q := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h
  exact ⟨q, hq⟩

/-- 验算两个给定的根 -/
theorem candidateRoots (a b x : ℤ) : ((X - C a)*(X - C b)).IsRoot x ↔ x = a ∨ x = b := by
  rw [Polynomial.root_mul, root_X_sub_C, root_X_sub_C]
  exact or_congr eq_comm eq_comm

/-- 根表中的根数上界 -/
theorem multiplicityCount (p : ℤ[X]) (d : ℕ) (bound : p.natDegree ≤ d) : p.roots.card ≤ d := by
  calc
    p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ d := bound

/-- 挑战：平方差的整数根 -/
theorem differenceSquares (a x : ℤ) : ((X^2 - C (a^2)) : ℤ[X]).IsRoot x ↔ x=a ∨ x = -a := by
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  exact sq_eq_sq_iff_eq_or_eq_neg

/-- 挑战：逐个提取两个不同根 -/
theorem twoDistinctFactors (p : ℤ[X]) (a b : ℤ) (ha : p.IsRoot a) (hb : p.IsRoot b) (different : b ≠ a) : (X - C a)*(X - C b) ∣ p := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  rw [hq] at hb ⊢
  have excluded : ¬(X-C a).IsRoot b := fun h => different (Eq.symm (root_X_sub_C.mp h))
  exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.mpr ((Polynomial.root_mul.mp hb).resolve_left excluded))

end OdysseyTest.PolynomialRoots
