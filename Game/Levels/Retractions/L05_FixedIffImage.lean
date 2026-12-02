import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 5
Title "固定点就是合法编码"
Introduction "证明 b 被先解码再编码保持，当且仅当 b 是某个输入的实际编码。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (b : β) : embed (project b)=b ↔ b ∈ Set.range embed := by
  Hint "固定点等式直接给出一个原像。"
  Hint (hidden := true) "反方向把 b 换成 embed x，再化简。"
  constructor
  · intro h
    exact ⟨project b,h⟩
  · rintro ⟨x,rfl⟩
    rw [recover]

Conclusion "固定点条件可当作编码合法性检验。"
