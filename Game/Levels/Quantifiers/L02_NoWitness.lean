import Game.Metadata
import Lean

World "Quantifiers"
Level 2
Title "排除所有见证"
Introduction "把不存在见证和逐点排除互相转化。"

Statement (α : Type) (P : α → Prop) : (¬ ∃ x, P x) ↔ ∀ x, ¬ P x := by
  Hint "先拆 iff。正向要用任意 x 构出一个被禁止的见证。"
  Hint (hidden := true) "若 hx : P x，则 ⟨x, hx⟩ 会推翻不存在见证的假设。"
  constructor
  · intro hn x hx
    exact hn ⟨x, hx⟩
  · intro hall he
    rcases he with ⟨x, hx⟩
    exact hall x hx

Conclusion "两个方向分别使用了存在量词的构造和消去。"
