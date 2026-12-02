import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OdysseyTest.Fibonacci

/-- 相邻两项并非总是严格增加 -/
theorem firstPlateau : Nat.fib 1 = Nat.fib 2 ∧ Nat.fib 2 < Nat.fib 3 := by
  simp [Nat.fib_add_two, show (3:ℕ)=1+2 by decide]

/-- 把递推写成一对状态 -/
theorem pairUpdate (n : ℕ) : (Nat.fib (n+1), Nat.fib (n+2)) = (Nat.fib (n+1), Nat.fib n + Nat.fib (n+1)) := by
  exact Prod.ext rfl Nat.fib_add_two

/-- 从正增量得到严格增长 -/
theorem positiveIncrement (n : ℕ) (hn : 0 < n) : Nat.fib (n+1) < Nat.fib (n+2) := by
  exact Nat.fib_lt_fib_succ (by omega)

/-- 由后一对恢复前项 -/
theorem reverseStep (n : ℕ) : Nat.fib (n+2) - Nat.fib (n+1) = Nat.fib n := by
  exact Nat.fib_add_two_sub_fib_add_one

/-- 把前缀和改写为下一项 -/
theorem prefixTotal (n : ℕ) : (∑ k ∈ Finset.range (n+1), Nat.fib k) = Nat.fib (n+2)-1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have step : Nat.fib (n+1+2) = Nat.fib (n+1) + Nat.fib (n+2) := Nat.fib_add_two
    have positive := Nat.fib_pos.mpr (show 0 < n+2 by omega)
    omega

/-- 相邻项的共同因子 -/
theorem coprimeNeighbors (n d : ℕ) (h : d ∣ Nat.fib n) (k : d ∣ Nat.fib (n+1)) : d ∣ 1 := by
  rw [← (Nat.fib_coprime_fib_succ n).gcd_eq_one]
  exact Nat.dvd_gcd h k

/-- 倍增一步得到平方和 -/
theorem doubleIndex (n : ℕ) : Nat.fib (2*n+1) = Nat.fib n^2 + Nat.fib (n+1)^2 := by
  simpa [Nat.add_comm] using Nat.fib_two_mul_add_one n

/-- 挑战：平方和的望远镜公式 -/
theorem sumOfSquares (n : ℕ) : (∑ k ∈ Finset.range (n+1), (Nat.fib k)^2) = Nat.fib n*Nat.fib (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have step := Nat.fib_add_two (n := n)
    nlinarith

/-- 挑战：指标互素传到数值，但逆向呢 -/
theorem coprimeIndices : (∀ m n, Nat.Coprime m n → Nat.Coprime (Nat.fib m) (Nat.fib n)) ∧ (∃ m n, ¬ Nat.Coprime m n ∧ Nat.Coprime (Nat.fib m) (Nat.fib n)) := by
  constructor
  · intro m n h
    have g := Nat.fib_gcd m n
    rw [h.gcd_eq_one, Nat.fib_one] at g
    exact Eq.symm g
  · refine ⟨2,4,?_,?_⟩ <;> decide

end OdysseyTest.Fibonacci
