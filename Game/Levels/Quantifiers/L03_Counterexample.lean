import Game.Metadata
import Lean

World "Quantifiers"
Level 3
Title "一个反例足以推翻全称"
Introduction "从反例构造全称命题的否定。"

Statement (α : Type) (P : α → Prop) : (∃ x, ¬ P x) → ¬ (∀ x, P x) := by
  Hint "把给定反例的 x 放进全称命题。"
  Hint (hidden := true) "若 hn : ¬ P x，则 hall x 正是一个被排除的证明。"
  intro he hall
  rcases he with ⟨x, hn⟩
  exact hn (hall x)

Conclusion "全称命题必须覆盖每个点，所以只需一个反例。"
