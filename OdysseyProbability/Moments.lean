import OdysseyProbability
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Odyssey.FiniteLaw

variable {Ω : Type*} [Fintype Ω]

/-- Event probability conditional on a positive-probability event. -/
noncomputable def given [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω)
    (_hb : 0 < P.mass b) : ℝ := P.mass (a ∩ b) / P.mass b

/-- Independence of two events in a finite law. -/
def independent [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) : Prop :=
  P.mass (a ∩ b) = P.mass a * P.mass b

/-- The weighted mean of a product of centered observables. -/
noncomputable def cov (P : FiniteLaw Ω) (X Y : Ω → ℝ) : ℝ :=
  P.mean (fun i => (X i-P.mean X)*(Y i-P.mean Y))

theorem mean_add (P : FiniteLaw Ω) (X Y : Ω → ℝ) :
    P.mean (fun i => X i + Y i) = P.mean X + P.mean Y := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_const (P : FiniteLaw Ω) (c : ℝ) : P.mean (fun _ => c) = c := by
  simp only [mean, ← Finset.sum_mul, P.total, one_mul]

theorem mean_mul_const (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) :
    P.mean (fun i => X i * c) = P.mean X * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

end Odyssey.FiniteLaw
