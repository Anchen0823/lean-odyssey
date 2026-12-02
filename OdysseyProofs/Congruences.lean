import Mathlib.Data.Nat.ModEq

namespace OdysseyTest.Congruences

/-- 同余就是余数相等 -/
theorem residues (m a b : ℕ) : a ≡ b [MOD m] ↔ a % m = b % m := by
  constructor <;> intro h <;> exact h

/-- 去掉模数的整倍数 -/
theorem discardMultiple (m k r : ℕ) : m * k + r ≡ r [MOD m] := by
  simp [Nat.ModEq]

/-- 换成较小的因数模数 -/
theorem reduceModulus (d m a b : ℕ) (hd : d ∣ m) (h : a ≡ b [MOD m]) : a ≡ b [MOD d] := by
  apply Nat.modEq_iff_dvd.mpr
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Nat.modEq_iff_dvd.mp h)

/-- 在多项式里替换代表元 -/
theorem polynomialSubstitution (m a b : ℕ) (h : a ≡ b [MOD m]) : a ^ 2 + 2 * a + 1 ≡ b ^ 2 + 2 * b + 1 [MOD m] := by
  simpa only [pow_two, two_mul] using (((h.mul h).add (h.add h)).add_right 1)

/-- 不能随意约去共同因子 -/
theorem nonunitFactor : 2 * 1 ≡ 2 * 4 [MOD 6] ∧ ¬ (1 ≡ 4 [MOD 6]) := by
  constructor
  · rfl
  · intro h
    change 1 % 6 = 4 % 6 at h
    omega

/-- 在互素条件下恢复约分 -/
theorem cancelCoprime (m c a b : ℕ) (hc : m.Coprime c) (h : c * a ≡ c * b [MOD m]) : a ≡ b [MOD m] := by
  apply Nat.ModEq.cancel_right_of_coprime hc
  simpa only [Nat.mul_comm a c, Nat.mul_comm b c] using h

/-- 两条余数约束的必要条件 -/
theorem compatibility (m n a b x : ℕ) (hx : x ≡ a [MOD m]) (hy : x ≡ b [MOD n]) : a ≡ b [MOD m.gcd n] := by
  apply Nat.ModEq.trans (b := x)
  · exact Nat.ModEq.of_dvd (Nat.gcd_dvd_left _ _) hx.symm
  · exact Nat.ModEq.of_dvd (Nat.gcd_dvd_right _ _) hy

/-- 挑战：从兼容性取出公共解 -/
theorem chineseRemainder (m n a b : ℕ) (ok : a ≡ b [MOD m.gcd n]) : ∃ x, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  exact ⟨_, (Nat.chineseRemainder' ok).2⟩

/-- 挑战：规定区间里的唯一解 -/
theorem canonicalResidue (m n x y : ℕ) (co : m.Coprime n) (hx : x < m * n) (hy : y < m * n) (hm : x ≡ y [MOD m]) (hn : x ≡ y [MOD n]) : x = y := by
  have h : x % (m*n) = y % (m*n) := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨hm, hn⟩
  simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using h

end OdysseyTest.Congruences
