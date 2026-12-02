import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

namespace OdysseyTest.PrimeFactors

/-- 枚举一个素数的正因数 -/
theorem primeDivisors (p d : ℕ) (hp : Nat.Prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  simpa only [Nat.dvd_prime hp] using hd

/-- 素数从乘积追到一个因子 -/
theorem productChoice (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ a*b) (ha : ¬p ∣ a) : p ∣ b := by
  exact (hp.coprime_iff_not_dvd.mpr ha).dvd_of_dvd_mul_left h

/-- 不同素数没有非平凡公因子 -/
theorem distinctPrimes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.Coprime q := by
  exact hp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))

/-- 读出因数表的成员 -/
theorem readFactorList (n p : ℕ) (hn : n ≠ 0) : p ∈ n.primeFactorsList ↔ p.Prime ∧ p ∣ n := by
  by_cases hp : p.Prime
  · simp [hp, Nat.mem_primeFactorsList_iff_dvd hn hp]
  · simp [hp, fun hm : p ∈ n.primeFactorsList => hp (Nat.prime_of_mem_primeFactorsList hm)]

/-- 从素因数表重建原数 -/
theorem rebuildNumber (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (lists : a.primeFactorsList = b.primeFactorsList) : a = b := by
  exact Nat.eq_of_perm_primeFactorsList ha hb (lists ▸ List.Perm.refl _)

/-- 具体分解中的重复因子 -/
theorem multiplicity : List.Perm [2, 2, 3, 7] (84 : ℕ).primeFactorsList ∧ ([2, 3, 7] : List ℕ).prod ≠ 84 := by
  refine ⟨Nat.primeFactorsList_unique (by decide) ?_, by decide⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide

/-- 比较两份候选分解 -/
theorem uniqueFactors (a b : List ℕ) (ha : ∀ p ∈ a, Nat.Prime p) (hb : ∀ p ∈ b, Nat.Prime p) (same : a.prod = b.prod) : List.Perm a b := by
  exact perm_of_prod_eq_prod same (fun p h => Nat.prime_iff.mp (ha p h)) (fun p h => Nat.prime_iff.mp (hb p h))

/-- 挑战：阶乘加一排除旧素数 -/
theorem factorialBarrier (n p : ℕ) (hp : p.Prime) (hd : p ∣ n.factorial + 1) : n < p := by
  by_contra! small
  have old := Nat.dvd_factorial hp.pos small
  have bad : p ∣ 1 := (Nat.dvd_add_iff_right old).mpr hd
  exact hp.not_dvd_one bad

/-- 挑战：越过任意素数上界 -/
theorem beyondBound (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨p, by omega, hp⟩

end OdysseyTest.PrimeFactors
