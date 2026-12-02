import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

namespace OdysseyTest.CosetIndex

/-- 从陪集读取成员检验 -/
theorem readCoset {G : Type*} [Group G] (H : Subgroup G) (x y : G) : (x : G ⧸ H)=(y : G ⧸ H) ↔ x⁻¹*y ∈ H := by
  constructor
  · exact QuotientGroup.eq.mp
  · exact QuotientGroup.eq.mpr

/-- 改变代表元而保持左陪集 -/
theorem changeRepresentative {G : Type*} [Group G] (H : Subgroup G) (x h : G) (mem : h ∈ H) : (x : G ⧸ H)=((x*h : G) : G ⧸ H) := by
  rw [QuotientGroup.eq]
  simpa using mem

/-- 同时平移两个代表元 -/
theorem translateBoth {G : Type*} [Group G] (H : Subgroup G) (g a b : G) : ((g*a : G) : G ⧸ H)=((g*b : G) : G ⧸ H) ↔ (a : G ⧸ H)=(b : G ⧸ H) := by
  rw [QuotientGroup.eq,QuotientGroup.eq]
  simp [mul_assoc]

/-- 用陪集数读指数 -/
theorem countQuotient {G : Type*} [Group G] (H : Subgroup G) (order : Nat.card G=36) (suborder : Nat.card H=9) : Nat.card (G ⧸ H)=4 := by
  have count := H.index_mul_card
  rw [order,suborder] at count
  rw [← H.index_eq_card]
  omega

/-- 嵌套子群的指数相乘 -/
theorem towerIndex {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (inside : H.relIndex K=4) (outside : K.index=3) : H.index=12 := by
  have total := Subgroup.relIndex_mul_index nest
  rw [inside,outside] at total
  exact total.symm

/-- 从嵌套关系推出阶的整除 -/
theorem subgroupDivides {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (size : Nat.card K=20) : Nat.card H ∣ 20 := by
  have divides := Subgroup.card_dvd_of_le nest
  simpa [size] using divides

/-- 只有一个陪集会发生什么 -/
theorem oneCoset {G : Type*} [Group G] (H : Subgroup G) (collapse : ∀ x : G, ((1:G) : G ⧸ H)=(x : G ⧸ H)) : H=⊤ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    simpa using QuotientGroup.eq.mp (collapse x)

/-- 挑战：排除不相容的中间子群 -/
theorem noIndexBetween {G : Type*} [Group G] (H : Subgroup G) (outer : H.index=12) : ¬ ∃ K : Subgroup G, H ≤ K ∧ K.index=5 := by
  intro cand
  obtain ⟨K,nest,idx⟩ := cand
  have product := Subgroup.relIndex_mul_index nest
  rw [outer,idx] at product
  omega

/-- 挑战：素数指数之间没有中间层 -/
theorem primeIndexMaximal {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (p : ℕ) (prime : p.Prime) (idx : H.index=p) : K=⊤ ∨ K=H := by
  by_cases top : K=⊤
  · exact Or.inl top
  · right
    have divides : K.index ∣ p := idx ▸ Subgroup.index_dvd_of_le nest
    have outer : K.index=p := ((Nat.dvd_prime prime).mp divides).resolve_left (fun h => top (Subgroup.index_eq_one.mp h))
    have product := Subgroup.relIndex_mul_index nest
    rw [idx,outer] at product
    apply le_antisymm _ nest
    apply Subgroup.relIndex_eq_one.mp
    apply Nat.eq_of_mul_eq_mul_right prime.pos
    simpa using product

end OdysseyTest.CosetIndex
