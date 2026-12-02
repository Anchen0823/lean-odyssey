import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

namespace OdysseyTest.Conditioning

/-- 交事件的概率上限 -/
theorem jointBound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) : P.mass (a ∩ b) ≤ P.mass b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
  intro i _ _
  exact P.nonneg i

/-- 条件概率落在单位区间 -/
theorem conditionalBounds {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : 0 ≤ P.given a b hb ∧ P.given a b hb ≤ 1 := by
  unfold FiniteLaw.given
  have joint : 0 ≤ P.mass (a∩b) := Finset.sum_nonneg (fun i _ => P.nonneg i)
  have upper : P.mass (a∩b) ≤ P.mass b := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ => P.nonneg i)
  exact ⟨div_nonneg joint hb.le,(div_le_one hb).mpr upper⟩

/-- 由条件概率还原交集 -/
theorem multiplyCondition {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : P.given a b hb * P.mass b = P.mass (a ∩ b) := by
  unfold FiniteLaw.given
  field_simp

/-- 已知自身发生 -/
theorem givenItself {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (b : Finset Ω) (hb : 0 < P.mass b) : P.given b b hb = 1 := by
  apply (div_eq_iff (ne_of_gt hb)).mpr
  simp

/-- 依条件事件划分总量 -/
theorem splitEvent {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) : P.mass (a ∩ b) + P.mass (a ∩ bᶜ) = P.mass a := by
  have alt : a∩bᶜ = a \ (a∩b) := by
    ext i
    by_cases hi : i ∈ a <;> simp [hi]
  rw [alt,add_comm]
  exact Finset.sum_sdiff Finset.inter_subset_left

/-- 混合两个条件分布 -/
theorem totalProbability {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) (hc : 0 < P.mass bᶜ) : P.mass a = P.given a b hb*P.mass b + P.given a bᶜ hc*P.mass bᶜ := by
  have h := splitEvent P a b
  rw [← multiplyCondition P a b hb, ← multiplyCondition P a bᶜ hc] at h
  exact Eq.symm h

/-- 对独立事件进行条件化 -/
theorem independentCondition {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : P.given a b hb = P.mass a ↔ P.independent a b := by
  unfold FiniteLaw.given FiniteLaw.independent
  constructor
  · intro h
    exact (div_eq_iff (ne_of_gt hb)).mp h
  · intro h
    exact (div_eq_iff (ne_of_gt hb)).mpr h

/-- 挑战：交换条件方向 -/
theorem reverseCondition {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (ha : 0 < P.mass a) (hb : 0 < P.mass b) : P.given a b hb = P.given b a ha * P.mass a / P.mass b := by
  unfold FiniteLaw.given
  rw [div_mul_cancel₀ _ (ne_of_gt ha), Finset.inter_comm b a]

/-- 挑战：稀有故障与报警 -/
theorem alarmPosterior {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (fault alarm : Finset Ω) (hf : 0 < P.mass fault) (hc : 0 < P.mass faultᶜ) (ha : 0 < P.mass alarm) (prior : P.mass fault = 1/100) (hit : P.given alarm fault hf = 9/10) (falseAlarm : P.given alarm faultᶜ hc = 1/10) : P.given fault alarm ha = 1/12 := by
  have joint := multiplyCondition P alarm fault hf
  have alternative := multiplyCondition P alarm faultᶜ hc
  have total := splitEvent P alarm fault
  have norm : P.mass faultᶜ + P.mass fault = 1 := (Finset.sum_compl_add_sum fault P.weight).trans P.total
  rw [hit,prior] at joint
  rw [falseAlarm] at alternative
  apply (div_eq_iff (ne_of_gt ha)).mpr
  rw [Finset.inter_comm]
  linarith

end OdysseyTest.Conditioning
