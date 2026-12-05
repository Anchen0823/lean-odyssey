import Game.Levels.Incidence.L07_CountBothSides
import OdysseyCounting

open Odyssey

World "Incidence"
Level 8
Title "挑战：有限容量的关联上界"
Introduction "每个小组至少需要 d 个工位，每个工位却至多可以服务 k 个小组。调度员想根据这些局部要求，判断整体安排是否可能。\n\n这是独立综合挑战。请证明左侧对象数乘 d 不超过右侧对象数乘 k，允许两侧类型是任意有限类型。"

Statement {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (d k : ℕ) (low : ∀ a, d ≤ degree R a) (high : ∀ b, degree (fun b a => R a b) b ≤ k) : Fintype.card α*d ≤ Fintype.card β*k := by
  calc
    Fintype.card α*d = ∑ _ : α, d := by simp
    _ ≤ ∑ a, degree R a := Finset.sum_le_sum (fun i _ => low i)
    _ = ∑ b, degree (fun b a => R a b) b := OdysseyIncidence.flip_total R
    _ ≤ ∑ _ : β, k := Finset.sum_le_sum (fun j _ => high j)
    _ = Fintype.card β*k := by simp

Conclusion "所有小组的度数之和至少为左侧总需求，而同一批关联按工位统计又不超过右侧总容量。双计数连接了两项不等式。"

/-- 每行的下界和每列的上界给出关联表的总容量限制。 -/
theorem OdysseyIncidence.capacity {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (d k : ℕ) (low : ∀ a, d ≤ degree R a) (high : ∀ b, degree (fun b a => R a b) b ≤ k) : Fintype.card α*d ≤ Fintype.card β*k :=
  MyGame.Incidence.level8 R d k low high

/-- 每行的下界和每列的上界给出关联表的总容量限制。 -/
TheoremDoc OdysseyIncidence.capacity as "OdysseyIncidence.capacity" in "有限和与计数"
NewTheorem OdysseyIncidence.capacity
