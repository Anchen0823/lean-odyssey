import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OdysseyTest.RingCharacteristic

/-- 何时一个自然数系数消失 -/
theorem vanishingCoefficient (R : Type*) [Ring R] (p n : ℕ) [CharP R p] (h : p ∣ n) : (n:R)=0 := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,CharP.cast_eq_zero R p,zero_mul]

/-- 自然数读数的碰撞 -/
theorem residuesInRing (R : Type*) [Ring R] (p a b : ℕ) [CharP R p] : (a:R)=(b:R) ↔ a%p=b%p := by
  constructor
  · exact (CharP.cast_eq_iff_mod_eq R p).mp
  · exact (CharP.cast_eq_iff_mod_eq R p).mpr

/-- 从一次零等式排除特征 -/
theorem readCharacteristic (R : Type*) [Ring R] (p : ℕ) [CharP R p] (h : ((35:ℕ):R)=0) : p=1 ∨ p=5 ∨ p=7 ∨ p=35 := by
  have divides := (CharP.cast_eq_zero_iff R p 35).mp h
  have bound := Nat.le_of_dvd (by decide : 0<35) divides
  have table : ∀ k : Fin 36, (k:ℕ) ∣ 35 → (k:ℕ)=1 ∨ (k:ℕ)=5 ∨ (k:ℕ)=7 ∨ (k:ℕ)=35 := by decide
  exact table ⟨p,by omega⟩ divides

/-- 合成特征中的零因子 -/
theorem compositeWithZeroDivisors : ∃ a b : ZMod 6, a≠0 ∧ b≠0 ∧ a*b=0 := by
  refine ⟨3,4,?_,?_,?_⟩ <;> decide

/-- 从域结构排除合数特征 -/
theorem primeOrZero (K : Type*) [Field K] (p : ℕ) [CharP K p] (pos : p ≠ 0) : p.Prime := by
  rcases CharP.char_is_prime_or_zero K p with prime | zero
  · exact prime
  · exact False.elim (pos zero)

/-- 利用特征消去中间项 -/
theorem frobeniusSum {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y z : R) : (x+y+z)^p=x^p+y^p+z^p := by
  change frobenius R p (x+y+z)=_
  rw [map_add,map_add]
  rfl

/-- 多次使用素数幂 -/
theorem powerPipeline {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) (m n : ℕ) : (x^(p^n))^(p^m)=x^(p^(m+n)) := by
  exact (iterateFrobenius_add_apply R p m n x).symm

/-- 挑战：从相等的素数幂恢复输入 -/
theorem cancelFrobenius (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (x y : K) : x^p=y^p ↔ x=y := by
  change (frobenius K p) x=(frobenius K p) y ↔ x=y
  exact (frobenius_inj K p).eq_iff

/-- 挑战：由两个整数观测确定域特征 -/
theorem classifyFiniteField (K : Type*) [Field K] (p : ℕ) [CharP K p] (a : ((14:ℕ):K)=0) (b : ((21:ℕ):K)=0) : p=7 := by
  have da := (CharP.cast_eq_zero_iff K p 14).mp a
  have db := (CharP.cast_eq_zero_iff K p 21).mp b
  have notOne := CharP.char_ne_one K p
  have bound := Nat.le_of_dvd (by decide : 0<14) da
  interval_cases p <;> norm_num at *

end OdysseyTest.RingCharacteristic
