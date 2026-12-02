import OdysseyCounting

open Odyssey

namespace OdysseyTest.Incidence

/-- 没有关联时的度数 -/
theorem noIncidence {α β : Type*} [Fintype β] (a : α) : degree (fun (_ : α) (_ : β) => False) a = 0 := by
  unfold degree
  simp

/-- 全关联时的度数 -/
theorem allNeighbors {α β : Type*} [Fintype β] (a : α) : degree (fun (_ : α) (_ : β) => True) a = Fintype.card β := by
  unfold degree
  simp

/-- 对角关系的度数 -/
theorem exactlyOneNeighbor {α : Type*} [Fintype α] [DecidableEq α] (a : α) : degree (fun x y : α => y=x) a = 1 := by
  have one : Finset.univ.filter (fun y : α => y=a) = {a} := by ext y; simp
  unfold degree
  rw [one]
  simp

/-- 增加关联只会增加度数 -/
theorem moreEdges {α β : Type*} [Fintype β] (R S : α → β → Prop) [∀ a b, Decidable (R a b)] [∀ a b, Decidable (S a b)] (h : ∀ a b, R a b → S a b) (a : α) : degree R a ≤ degree S a := by
  simp only [degree,Finset.card_filter]
  apply Finset.sum_le_sum
  intro b _
  by_cases hr : R a b
  · simp [hr,h a b hr]
  · simp [hr]

/-- 已有与缺失的关联 -/
theorem missingEdges {α β : Type*} [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (a : α) : degree R a + degree (fun x y => ¬R x y) a = Fintype.card β := by
  unfold degree
  simpa only [Finset.card_univ] using (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β)) (R a))

/-- 把度数之和写成零一矩阵的和 -/
theorem incidenceMatrix {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] : (∑ a, degree R a) = ∑ a, ∑ b, if R a b then 1 else 0 := by
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.card_filter _ _

/-- 行求和与列求和 -/
theorem countBothSides {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] : (∑ a, degree R a) = ∑ b, degree (fun b a => R a b) b := by
  unfold degree
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

/-- 挑战：有限容量的关联上界 -/
theorem capacityBound {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (d k : ℕ) (low : ∀ a, d ≤ degree R a) (high : ∀ b, degree (fun b a => R a b) b ≤ k) : Fintype.card α*d ≤ Fintype.card β*k := by
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun a _ => low a)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun b _ => high b)
  rw [countBothSides R] at lower
  have h := le_trans lower upper
  simpa using h

/-- 挑战：寻找至少五项任务的工位 -/
theorem overloadedStation (R : Fin 10 → Fin 9 → Prop) [∀ a b, Decidable (R a b)] (h : ∀ a, 4 ≤ degree R a) : ∃ b, 5 ≤ degree (fun b a => R a b) b := by
  by_contra none
  have cap : ∀ b, degree (fun b a => R a b) b ≤ 4 := fun b => by
    have no : ¬5 ≤ degree (fun b a => R a b) b := fun many => none ⟨b,many⟩
    omega
  have count : 10*4 ≤ 9*4 := by simpa using capacityBound R 4 4 h cap
  omega

end OdysseyTest.Incidence
