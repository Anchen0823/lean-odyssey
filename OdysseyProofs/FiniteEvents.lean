import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

namespace OdysseyTest.FiniteEvents

/-- 空事件的权重 -/
theorem emptyMass {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) : P.mass ∅ = 0 := by
  exact Finset.sum_empty

/-- 全空间的权重 -/
theorem totalMass {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) : P.mass Finset.univ = 1 := by
  simpa only [FiniteLaw.mass] using P.total

/-- 读取单点事件 -/
theorem singleOutcome {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (x : Ω) : P.mass {x} = P.weight x := by
  exact Finset.sum_singleton _ _

/-- 扩大事件 -/
theorem enlargeEvent {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) {s t : Finset Ω} (h : s ⊆ t) : P.mass s ≤ P.mass t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro i _ _
  exact P.nonneg i

/-- 互斥事件相加 -/
theorem disjointEvents {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) {s t : Finset Ω} (h : Disjoint s t) : P.mass (s ∪ t) = P.mass s + P.mass t := by
  unfold FiniteLaw.mass
  rw [Finset.sum_union h]

/-- 失效与成功的概率 -/
theorem complementMass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s : Finset Ω) : P.mass sᶜ = 1 - P.mass s := by
  apply eq_sub_of_add_eq
  exact (Finset.sum_compl_add_sum s P.weight).trans P.total

/-- 比较两枚偏币 -/
theorem twoOutcomes (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) : (FiniteLaw.twoPoint p hp hp').mass {0} ≤ (FiniteLaw.twoPoint q hq hq').mass {0} ↔ p ≤ q := by
  change (∑ i ∈ ({0} : Finset (Fin 2)), (FiniteLaw.twoPoint p hp hp').weight i) ≤ (∑ i ∈ ({0} : Finset (Fin 2)), (FiniteLaw.twoPoint q hq hq').weight i) ↔ p ≤ q
  rw [Finset.sum_singleton, Finset.sum_singleton]
  rfl

/-- 挑战：含重叠的事件 -/
theorem inclusionExclusion {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s t : Finset Ω) : P.mass (s ∪ t) = P.mass s + P.mass t - P.mass (s ∩ t) := by
  have h : P.mass (s ∪ t) + P.mass (s ∩ t) = P.mass s + P.mass t := Finset.sum_union_inter
  linarith

/-- 挑战：只知道边缘概率 -/
theorem intersectionBound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s t : Finset Ω) (a b : ℝ) (hs : a ≤ P.mass s) (ht : b ≤ P.mass t) : a+b-1 ≤ P.mass (s ∩ t) := by
  have u : P.mass (s ∪ t) ≤ ∑ x, P.weight x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => P.nonneg i)
  rw [P.total] at u
  have h : P.mass (s ∪ t) + P.mass (s ∩ t) = P.mass s + P.mass t := Finset.sum_union_inter
  linarith

end OdysseyTest.FiniteEvents
