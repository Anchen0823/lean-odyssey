import Game.Levels.Incidence.L07_CountBothSides
import OdysseyCounting

open Odyssey

World "Incidence"
Level 8
Title "挑战：有限容量的关联上界"
Introduction "每个左侧对象至少有 d 项关联，每个右侧对象至多接收 k 项。给出两边对象数必须满足的容量不等式。\n\n左右两侧在数同一批关联。核对各自给出的是最低需求还是最高容量。 需要回看相关练习时，可打开[行求和与列求和](../incidence/7)。"

Statement {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (d k : ℕ) (low : ∀ a, d ≤ degree R a) (high : ∀ b, degree (fun b a => R a b) b ≤ k) : Fintype.card α*d ≤ Fintype.card β*k := by
  calc
    Fintype.card α*d = ∑ _ : α, d := by simp
    _ ≤ ∑ a, degree R a := Finset.sum_le_sum (fun i _ => low i)
    _ = ∑ b, degree (fun b a => R a b) b := OdysseyIncidence.flip_total R
    _ ≤ ∑ _ : β, k := Finset.sum_le_sum (fun j _ => high j)
    _ = Fintype.card β*k := by simp

Conclusion "只知道每个度数的界，也足以排除某些安排。"

/-- 每行的下界和每列的上界给出关联表的总容量限制。 -/
theorem OdysseyIncidence.capacity {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (d k : ℕ) (low : ∀ a, d ≤ degree R a) (high : ∀ b, degree (fun b a => R a b) b ≤ k) : Fintype.card α*d ≤ Fintype.card β*k :=
  MyGame.Incidence.level8 R d k low high

/-- 每行的下界和每列的上界给出关联表的总容量限制。 -/
TheoremDoc OdysseyIncidence.capacity as "OdysseyIncidence.capacity" in "有限和与计数"
NewTheorem OdysseyIncidence.capacity
