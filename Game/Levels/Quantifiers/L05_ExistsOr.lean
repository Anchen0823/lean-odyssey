import Game.Metadata
import Lean

World "Quantifiers"
Level 5
Title "存在量词与析取"
Introduction "追踪析取分支中的见证，建立两个存在命题的析取。"

Statement (α : Type) (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  Hint "先打开见证，再对该点所属的分支分类。"
  Hint (hidden := true) "逆向也需要分别打开两个分支各自的见证。"
  constructor
  · intro h
    rcases h with ⟨x, hp | hq⟩
    · left
      exact ⟨x, hp⟩
    · right
      exact ⟨x, hq⟩
  · intro h
    rcases h with ⟨x, hp⟩ | ⟨x, hq⟩
    · exact ⟨x, Or.inl hp⟩
    · exact ⟨x, Or.inr hq⟩

Conclusion "两边对见证的要求都在被选中的那个分支中。"
