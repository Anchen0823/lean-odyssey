import Mathlib.Tactic.Ring

namespace OdysseyTest.Invariants

/-- 每一步都保持原值 -/
theorem constant (u : Nat → Nat) (step : ∀ k, u (k + 1) = u k) (n : Nat) : u n = u 0 := by
  exact Nat.rec (motive := fun k => u k = u 0) rfl (fun k ih => (step k).trans ih) n

/-- 一步一次的累积 -/
theorem unitStep (u : Nat → Nat) (step : ∀ k, u (k + 1) = u k + 1) (n : Nat) : u n = u 0 + n := by
  induction n with
  | zero => simp
  | succ k ih => rw [step k, ih]; rfl

/-- 同样的初值与更新 -/
theorem sameOrbit (F u v : Nat → Nat) (h0 : u 0 = v 0) (hu : ∀ k, u (k + 1) = F (u k)) (hv : ∀ k, v (k + 1) = F (v k)) (n : Nat) : u n = v n := by
  induction n with
  | zero => exact h0
  | succ k ih => rw [hu k, hv k, ih]

/-- 两个性质一起归纳 -/
theorem coupled (P Q : Nat → Prop) (hp : P 0) (hq : Q 0) (sp : ∀ k, Q k → P (k + 1)) (sq : ∀ k, P k → Q (k + 1)) (n : Nat) : P n ∧ Q n := by
  exact Nat.rec (motive := fun k => P k ∧ Q k) ⟨hp, hq⟩ (fun k h => ⟨sp k h.right, sq k h.left⟩) n

/-- 每两步回到原值 -/
theorem twoSteps (u : Nat → Nat) (step : ∀ k, u (k + 2) = u k) (n : Nat) : u (2 * n) = u 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simpa only [Nat.mul_succ] using (step (2 * k)).trans ih

/-- 从一步增长到全程下界 -/
theorem nondecreasing (u : Nat → Nat) (step : ∀ k, u k ≤ u (k + 1)) (n : Nat) : u 0 ≤ u n := by
  exact Nat.rec (motive := fun k => u 0 ≤ u k) (Nat.le_refl _) (fun k h => h.trans (step k)) n

/-- 估计线性增长的上界 -/
theorem envelope (u : Nat → Nat) (c : Nat) (start : u 0 ≤ c) (step : ∀ k, u (k + 1) ≤ u k + 2) (n : Nat) : u n ≤ c + 2 * n := by
  induction n with
  | zero => simpa using start
  | succ k ih =>
    have h := step k
    omega

/-- 两个计数器的守恒量 -/
theorem conservation (a b : Nat → Int) (ha : ∀ k, a (k + 1) = a k + 1) (hb : ∀ k, b (k + 1) = b k - 1) (n : Nat) : a n + b n = a 0 + b 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc
      a (k + 1) + b (k + 1) = (a k + 1) + (b k - 1) := congrArg₂ (· + ·) (ha k) (hb k)
      _ = a k + b k := by ring
      _ = _ := ih

end OdysseyTest.Invariants
