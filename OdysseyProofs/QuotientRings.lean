import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

namespace OdysseyTest.QuotientRings

/-- 理想吸收外部因子 -/
theorem absorbFactor {R : Type*} [CommRing R] (I : Ideal R) (x r : R) (hx : x ∈ I) : r*x ∈ I := by
  exact I.smul_mem r hx

/-- 哪些元素变为零 -/
theorem zeroClass {R : Type*} [CommRing R] (I : Ideal R) (a : R) : Ideal.Quotient.mk I a = 0 ↔ a ∈ I := by
  rw [← map_zero (Ideal.Quotient.mk I), Ideal.Quotient.eq, sub_zero]

/-- 计算两个余类是否相等 -/
theorem sameClass {R : Type*} [CommRing R] (I : Ideal R) (a b : R) : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ a-b ∈ I := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]

/-- 加上理想元素保持商类 -/
theorem addNoise {R : Type*} [CommRing R] (I : Ideal R) (x t : R) (ht : t ∈ I) : Ideal.Quotient.mk I (x+t) = Ideal.Quotient.mk I x := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mpr
  simpa using ht

/-- 乘法与代表元的选择 -/
theorem multiplyClasses {R : Type*} [CommRing R] (I : Ideal R) (a b c d : R) (hab : a-b ∈ I) (hcd : c-d ∈ I) : Ideal.Quotient.mk I (a*c) = Ideal.Quotient.mk I (b*d) := by
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) _ _).mpr
  have expand : a*c-b*d = c*(a-b) + b*(c-d) := by ring
  rw [expand]
  exact I.add_mem (I.mul_mem_left c hab) (I.mul_mem_left b hcd)

/-- 主理想上的整数余类 -/
theorem integerModulus (m a b : ℤ) : Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) a = Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) b ↔ m ∣ a-b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← ht, mul_comm]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht, mul_comm]⟩

/-- 把环同态降到商环 -/
theorem descendMap {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (f : R →+* S) (kills : ∀ x ∈ I, f x = 0) (a : R) : Ideal.Quotient.lift I f kills (Ideal.Quotient.mk I a) = f a := by
  exact Ideal.Quotient.lift_mk I f kills

/-- 挑战：商上的映射由代表元决定 -/
theorem uniqueDescent {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (f g : R ⧸ I →+* S) (same : ∀ x : R, f (Ideal.Quotient.mk I x) = g (Ideal.Quotient.mk I x)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  exact same

/-- 挑战：从小理想换到大理想 -/
theorem mapBetweenQuotients {R : Type*} [CommRing R] (I J : Ideal R) (hIJ : I ≤ J) : ∃ f : R ⧸ I →+* R ⧸ J, ∀ x : R, f (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  refine ⟨Ideal.Quotient.factor hIJ, ?_⟩
  intro x
  rfl

end OdysseyTest.QuotientRings
