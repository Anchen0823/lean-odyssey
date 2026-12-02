import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 7
Title "用一个可判定条件定位失败"
Introduction "不能同时满足 P 与 Q，并且可以判定 P。给出一个确定的失败分支。"

Statement (P Q : Prop) [Decidable P] : ¬(P ∧ Q) → ¬P ∨ ¬Q := by
  Hint "先判定 P。若 P 成立，Q 会导致被禁止的合取。"
  Hint (hidden := true) "用 by_cases p : P 后决定给 Or.inl 还是 Or.inr。"
  intro h
  by_cases p : P
  · exact Or.inr (fun q => h ⟨p,q⟩)
  · exact Or.inl p

Conclusion "只需能够判定其中一个条件。"
