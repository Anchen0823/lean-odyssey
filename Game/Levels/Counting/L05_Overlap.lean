import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 5
Title "两集合计数中的重复项"
Introduction "说明为什么两个集合的大小相加时会重复计入交集。\n\n相关练习：[包含且同样大](../counting/4)。"

Statement (s t : Finset Nat) : (s ∪ t).card + (s ∩ t).card = s.card + t.card := by
  Hint "同时属于 s 和 t 的元素在右侧出现两次。输入 `exact Finset.card_union_add_card_inter s t`。"
  Hint (hidden := true) "Finset.card_union_add_card_inter 给出这个保持自然数加法的版本。"
  exact Finset.card_union_add_card_inter s t

Conclusion "左侧在并集之外再计一次交集，恰好补足右侧的重数。"

/-- 并集与交集的基数之和等于两个集合基数之和。 -/
TheoremDoc Finset.card_union_add_card_inter as "Finset.card_union_add_card_inter" in "组合计数"
NewTheorem Finset.card_union_add_card_inter
