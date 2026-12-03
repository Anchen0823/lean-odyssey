import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 4
Title "包含且同样大"
Introduction "用包含和基数约束判定有限集合相等。\n\n相关练习：[子集与剩余部分](../counting/3)。"

Statement (s t : Finset Nat) (hst : s ⊆ t) (hcard : t.card ≤ s.card) : s = t := by
  Hint "若大集合多出一个元素，它的基数必须严格更大。输入 `exact Finset.eq_of_subset_of_card_le hst hcard`。"
  Hint (hidden := true) "将 hst 和 hcard 按此顺序传给 Finset.eq_of_subset_of_card_le。"
  exact Finset.eq_of_subset_of_card_le hst hcard

Conclusion "这里用到了有限性；对于无限集合，真子集也可能等势。"

/-- 包含关系配合反向的基数不等式可以判定相等。 -/
TheoremDoc Finset.eq_of_subset_of_card_le as "Finset.eq_of_subset_of_card_le" in "组合计数"
NewTheorem Finset.eq_of_subset_of_card_le
