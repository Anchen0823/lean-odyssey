import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 7
Title "用一个可判定条件定位失败"
Introduction "上一关从明确的失败分支推出不能同时通过。这次你只知道两项检查不能同时通过，但设备能够判定 P。\n\n对 P 作分类讨论：如果 P 不成立，就得到第一种失败；如果 P 成立，则 Q 的任何证据都会导致被禁止的合取。"

Statement (P Q : Prop) [Decidable P] : ¬(P ∧ Q) → ¬P ∨ ¬Q := by
  Hint "先引入 h，再用 `by_cases p : P`。根据 p 的真假选择析取的分支。"
  Hint (hidden := true) "正分支构造 `Or.inr (fun q => h ⟨p,q⟩)`；负分支使用 `Or.inl p`。"
  intro h
  by_cases p : P
  · exact Or.inr (fun q => h ⟨p,q⟩)
  · exact Or.inl p

Conclusion "只要能够判定其中一项，就足以定位至少一个失败条件。不需要额外要求 Q 可判定。"
