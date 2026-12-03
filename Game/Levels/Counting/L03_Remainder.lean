import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 3
Title "子集与剩余部分"
Introduction "把大集合分成指定子集与它的补足部分。\n\n相关练习：[删去一个已知成员](../counting/2)。"

Statement (s t : Finset Nat) (h : s ⊆ t) : (t \ s).card + s.card = t.card := by
  Hint "因为 s ⊆ t，剩余部分与 s 不相交，合起来正是 t。输入 `exact Finset.card_sdiff_add_card_eq_card h`。"
  Hint (hidden := true) "Finset.card_sdiff_add_card_eq_card 接受子集证明。"
  exact Finset.card_sdiff_add_card_eq_card h

Conclusion "计数加法对应一个不相交且覆盖全体的划分。"

/-- 对于 s⊆t，将 t 分为 s 与 t\\s 两块。 -/
TheoremDoc Finset.card_sdiff_add_card_eq_card as "Finset.card_sdiff_add_card_eq_card" in "组合计数"
NewTheorem Finset.card_sdiff_add_card_eq_card
