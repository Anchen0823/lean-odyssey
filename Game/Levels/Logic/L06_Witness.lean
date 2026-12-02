import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 6
Title "搬运一个见证"
Introduction "已知至少一点满足 P，在相同的点建立 Q。"

Statement (α : Type) (P Q : α → Prop) (step : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x := by
  Hint "拆开存在前提，保留见证与它的性质。"
  Hint (hidden := true) "尝试 `rcases h with ⟨x, hx⟩`，再用 x 作为输出的见证。"
  intro h
  rcases h with ⟨x, hx⟩
  use x
  exact step x hx

Conclusion "存在量词包含一个对象，以及关于该对象的证明。"

NewTactic use
