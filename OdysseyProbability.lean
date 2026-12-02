import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace Odyssey

/-- A finite probability law assigns nonnegative weights whose sum is one. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω]

/-- The probability of an event is its total weight. -/
noncomputable def mass (P : FiniteLaw Ω) (s : Finset Ω) : ℝ := ∑ x ∈ s, P.weight x

/-- The expectation of a real-valued observable. -/
noncomputable def mean (P : FiniteLaw Ω) (X : Ω → ℝ) : ℝ := ∑ x, P.weight x * X x

/-- The second central moment of an observable. -/
noncomputable def variance (P : FiniteLaw Ω) (X : Ω → ℝ) : ℝ :=
  P.mean (fun x => (X x - P.mean X)^2)

/-- Two outcomes, with probability p assigned to outcome zero. -/
noncomputable def twoPoint (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : FiniteLaw (Fin 2) where
  weight i := if i = 0 then p else 1-p
  nonneg i := by
    by_cases h : i = 0
    · simpa [h] using hp
    · simpa [h] using sub_nonneg.mpr h1
  total := by simp [Fin.sum_univ_two]

end FiniteLaw
end Odyssey
