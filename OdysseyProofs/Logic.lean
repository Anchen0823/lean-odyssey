import Mathlib.Tactic.Use

namespace OdysseyTest.Logic

/-- 把假设交还给目标 -/
theorem identity (P : Prop) : P → P := by
  exact fun hp => hp

/-- 交换两个条件 -/
theorem swapAnd (P Q : Prop) : P ∧ Q → Q ∧ P := by
  rintro ⟨hp, hq⟩
  exact ⟨hq, hp⟩

/-- 两条可能的路 -/
theorem swapOr (P Q : Prop) : P ∨ Q → Q ∨ P := by
  exact Or.symm

/-- 一侧已被排除 -/
theorem negateOr (P Q : Prop) (hn : ¬ P) : (P ∨ Q) ↔ Q := by
  exact ⟨fun h => h.elim (fun hp => (hn hp).elim) id, Or.inr⟩

/-- 在指定点使用全称命题 -/
theorem atPoint (α : Type) (P Q : α → Prop) (step : ∀ x, P x → Q x) (allP : ∀ x, P x) : ∀ x, Q x := by
  exact fun x => step _ (allP x)

/-- 搬运一个见证 -/
theorem witness (α : Type) (P Q : α → Prop) (step : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x := by
  rintro ⟨x, hx⟩
  exact ⟨x, step x hx⟩

end OdysseyTest.Logic
