import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

namespace OdysseyTest.GroupActions

/-- 一次操作进入轨道 -/
theorem reachWitness {G X : Type*} [Group G] [MulAction G X] (g : G) (x y : X) (h : g • x=y) : y ∈ orbit G x := by
  apply mem_orbit_iff.mpr
  exact ⟨g,h⟩

/-- 从可达操作恢复起点 -/
theorem reverseReach {G X : Type*} [Group G] [MulAction G X] (x y : X) (h : y ∈ orbit G x) : ∃ undo : G, undo • y=x := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g⁻¹,?_⟩
  rw [← hg,inv_smul_smul]

/-- 拼接两段可达路径 -/
theorem composeRoute {G X : Type*} [Group G] [MulAction G X] (x y z : X) (h : y ∈ orbit G x) (k : z ∈ orbit G y) : z ∈ orbit G x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨b*a,?_⟩
  change (b*a) • x=z
  change a • x=y at ha
  change b • y=z at hb
  rw [mul_smul,ha,hb]

/-- 稳定状态的相对操作 -/
theorem stabilizerClosure {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) (ha : a ∈ stabilizer G x) (hb : b ∈ stabilizer G x) : a⁻¹*b ∈ stabilizer G x := by
  apply (stabilizer G x).mul_mem
  · exact (stabilizer G x).inv_mem ha
  · exact hb

/-- 两个操作何时无法分辨 -/
theorem sameObservation {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) : a • x=b • x ↔ a⁻¹*b ∈ stabilizer G x := by
  change a • x=b • x ↔ (a⁻¹*b) • x=x
  rw [mul_smul]
  constructor
  · intro eqn
    simpa using congrArg (fun y : X => a⁻¹ • y) eqn.symm
  · intro eqn
    simpa using (congrArg (fun y : X => a • y) eqn).symm

/-- 相交的轨道相同 -/
theorem orbitOverlap {G X : Type*} [Group G] [MulAction G X] (x y z : X) (hx : z ∈ orbit G x) (hy : z ∈ orbit G y) : orbit G x=orbit G y := by
  have left : orbit G z=orbit G x := orbit_eq_iff.mpr hx
  have right : orbit G z=orbit G y := orbit_eq_iff.mpr hy
  rw [← left,right]

/-- 计数状态与稳定操作 -/
theorem orbitMultiplicity {G X : Type*} [Group G] [MulAction G X] [Finite G] (x : X) : Nat.card (orbit G x)*Nat.card (stabilizer G x)=Nat.card G := by
  have transfer := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
  simpa [Nat.card_prod] using transfer

/-- 挑战：素数阶群的轨道长度 -/
theorem primeOrbit {G X : Type*} [Group G] [MulAction G X] [Finite G] (x : X) (p : ℕ) (hp : p.Prime) (order : Nat.card G=p) : Nat.card (orbit G x)=1 ∨ Nat.card (orbit G x)=p := by
  have count := orbitMultiplicity (G:=G) x
  rw [order] at count
  exact (Nat.dvd_prime hp).mp ⟨_,count.symm⟩

/-- 挑战：何时能从状态辨认操作 -/
theorem identifyOperation {G X : Type*} [Group G] [MulAction G X] (x : X) : Function.Injective (fun g : G => g • x) ↔ ∀ a : G, a ∈ stabilizer G x → a=1 := by
  constructor
  · intro unique a fixed
    apply unique
    exact (mem_stabilizer_iff.mp fixed).trans (one_smul G x).symm
  · intro only a b same
    apply inv_mul_eq_one.mp
    exact only _ ((sameObservation a b x).mp same)

end OdysseyTest.GroupActions
