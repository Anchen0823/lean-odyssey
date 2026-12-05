import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 9
Title "挑战：一个等价于排中律的原则"
Introduction "若所有蕴含都能拆成否定前件或肯定后件，推出排中律；再从排中律恢复拆分原则。\n\n两种逻辑原则之间有两个方向。一个方向可以假设的原则，在另一方向正是待证目标。 需要回看相关练习时，可打开[用一个可判定条件定位失败](../decisions/7)。"

Statement : (∀ P Q : Prop, (P → Q) → ¬P ∨ Q) ↔ (∀ P : Prop, P ∨ ¬P) := by
  constructor
  · intro split P
    rcases split P P (fun x => x) with np | p
    · exact Or.inr np
    · exact Or.inl p
  · intro dichotomy P Q f
    rcases dichotomy P with p | np
    · exact Or.inr (f p)
    · exact Or.inl np

Conclusion "对恒等蕴含使用拆分原则，就能决定任意命题。"
