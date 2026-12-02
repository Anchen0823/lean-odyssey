import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace OdysseyTest.Divisibility

/-- 商就是见证 -/
theorem multiple (d k : Int) : d ∣ d * k := by
  exact dvd_mul_right d k

/-- 公因数整除和 -/
theorem add (d a b : Int) (ha : d ∣ a) (hb : d ∣ b) : d ∣ a + b := by
  exact Int.dvd_add ha hb

/-- 串起两个商 -/
theorem chain (a b c : Int) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  exact dvd_trans hab hbc

/-- 从和中减去已知倍数 -/
theorem subtract (d a b : Int) (hs : d ∣ a + b) (ha : d ∣ a) : d ∣ b := by
  rcases hs with ⟨u, hu⟩
  rcases ha with ⟨v, hv⟩
  refine ⟨u - v, ?_⟩
  calc
    b = (a + b) - a := by ring
    _ = d * u - d * v := congrArg₂ (· - ·) hu hv
    _ = _ := by ring

/-- 所有整数线性组合 -/
theorem linear (d a b m n : Int) (ha : d ∣ a) (hb : d ∣ b) : d ∣ m * a + n * b := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  exact ⟨m * u + n * v, by ring⟩

/-- 自然数中的相互整除 -/
theorem mutualNat (a b : Nat) (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  by_cases ha : a = 0
  · subst a
    exact (Nat.eq_zero_of_zero_dvd hab).symm
  by_cases hb : b = 0
  · subst b
    exact Nat.eq_zero_of_zero_dvd hba
  exact Nat.le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hab)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hba)

/-- 相反数带来的反例 -/
theorem sign (a : Int) (h : 0 < a) : (a ∣ -a) ∧ ((-a) ∣ a) ∧ a ≠ -a := by
  exact ⟨⟨-1, by simp⟩, ⟨-1, by simp⟩, by omega⟩

/-- 挑战：相邻整数的公因数 -/
theorem consecutive (d a : Int) (h : d ∣ a) (hs : d ∣ a + 1) : d ∣ 1 := by
  rcases h with ⟨u, rfl⟩
  rcases hs with ⟨v, hv⟩
  refine ⟨v-u, ?_⟩
  calc
    (1 : Int) = (d*u+1) - d*u := by ring
    _ = d*v - d*u := congrArg (· - d*u) hv
    _ = _ := by ring

end OdysseyTest.Divisibility
