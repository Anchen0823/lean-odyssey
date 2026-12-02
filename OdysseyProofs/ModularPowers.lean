import Mathlib.FieldTheory.Finite.Basic

namespace OdysseyTest.ModularPowers

/-- 对同余的底数取幂 -/
theorem powerOfCongruence (n a b j : ℕ) (h : a ≡ b [MOD n]) : a^j ≡ b^j [MOD n] := by
  induction j with
  | zero => rfl
  | succ j ih => simpa [pow_succ] using ih.mul h

/-- 把一个周期重复任意次 -/
theorem repeatedPeriod (a n k q : ℕ) (h : a^k ≡ 1 [MOD n]) : a^(k*q) ≡ 1 [MOD n] := by
  simpa only [pow_mul, one_pow] using h.pow q

/-- 将指数平移一个周期 -/
theorem shiftExponent (a n k r : ℕ) (h : a^k ≡ 1 [MOD n]) : a^(r+k) ≡ a^r [MOD n] := by
  have step := h.mul_left (a^r)
  simpa [pow_add] using step

/-- 按余数拆分指数 -/
theorem reduceExponent (a n k r : ℕ) (h : a^k ≡ 1 [MOD n]) : a^r ≡ a^(r%k) [MOD n] := by
  have exponent := Nat.mod_add_div r k
  have periodic : a^(r%k + k*(r/k)) ≡ a^(r%k) [MOD n] := by
    rw [pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (a^(r%k))).mul (h.pow (r/k))
  simpa only [exponent] using periodic

/-- 三的幂的末位 -/
theorem lastDigit (q : ℕ) : 3^(4*q+2) ≡ 9 [MOD 10] := by
  have h : (3:ℕ)^4 ≡ 1 [MOD 10] := by decide
  have small := reduceExponent 3 10 4 (4*q+2) h
  have rem : (4*q+2)%4=2 := by omega
  have value : (3:ℕ)^2=9 := by decide
  simpa only [rem, value] using small

/-- 用欧拉函数给出周期 -/
theorem eulerPeriod (a n q r : ℕ) (ha : Nat.Coprime a n) : a^(Nat.totient n*q+r) ≡ a^r [MOD n] := by
  have block : a^(Nat.totient n*q) ≡ 1 [MOD n] := by simpa [pow_mul] using (Nat.ModEq.pow_totient ha).pow q
  rw [pow_add]
  simpa using block.mul_right (a^r)

/-- 素数模数上的费马小定理 -/
theorem primePeriod (p a : ℕ) (hp : Nat.Prime p) (ha : ¬p ∣ a) : a^(p-1) ≡ 1 [MOD p] := by
  rw [← Nat.totient_prime hp]
  exact Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr ha).symm)

/-- 挑战：两个大指数的比较 -/
theorem congruentExponents (a n k r s : ℕ) (h : a^k ≡ 1 [MOD n]) (hrs : r ≡ s [MOD k]) : a^r ≡ a^s [MOD n] := by
  calc
    a^r ≡ a^(r%k) [MOD n] := reduceExponent a n k r h
    _ = a^(s%k) := congrArg (fun j => a^j) hrs
    _ ≡ a^s [MOD n] := (reduceExponent a n k s h).symm

/-- 挑战：合并两个互素模数的幂周期 -/
theorem jointPeriod (a m n : ℕ) (hmn : Nat.Coprime m n) (ham : Nat.Coprime a m) (han : Nat.Coprime a n) : a^(Nat.lcm (Nat.totient m) (Nat.totient n)) ≡ 1 [MOD m*n] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp
  constructor
  · obtain ⟨q,hq⟩ := Nat.dvd_lcm_left (Nat.totient m) (Nat.totient n)
    rw [hq,pow_mul]
    simpa using (Nat.ModEq.pow_totient ham).pow q
  · obtain ⟨q,hq⟩ := Nat.dvd_lcm_right (Nat.totient m) (Nat.totient n)
    rw [hq,pow_mul]
    simpa using (Nat.ModEq.pow_totient han).pow q

end OdysseyTest.ModularPowers
