import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 9
Title "挑战：一个等价于排中律的原则"
Introduction "档案员提出一种普遍规则：只要 P 能推出 Q，就一定能证明 ¬P 或 Q。林舟提醒你，这种规则比普通的蕴含更强。\n\n这是独立综合挑战。请证明该规则与任意命题的排中律等价。"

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

Conclusion "将规则应用于 P → P，就能得到 P 的真假析取。反过来，排中律允许对前件分类讨论，从而恢复规则。这说明某些看似普通的逻辑变形实际包含经典推理原则。"
