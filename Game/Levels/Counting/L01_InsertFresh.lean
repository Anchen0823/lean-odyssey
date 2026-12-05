import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 1
Title "新元素使基数增加一"
Introduction "确认新增元素以前不在集合中，再计算插入后的大小。\n\n相关练习：[删除之后再放回](../finset/6)。"

Statement (s : Finset Nat) (a : Nat) (ha : a ∉ s) : (insert a s).card = s.card + 1 := by
  Hint "插入已经存在的元素不会增加基数，ha 排除了这一情况。输入 `exact Finset.card_insert_of_notMem ha`。"
  Hint (hidden := true) "Finset.card_insert_of_notMem 需要的前提正是 ha。"
  exact Finset.card_insert_of_notMem ha

Conclusion "元素的互异性是计数公式的一部分。"

/-- 计算插入一个新成员后的有限集合基数。 -/
TheoremDoc Finset.card_insert_of_notMem as "Finset.card_insert_of_notMem" in "组合计数"
NewTheorem Finset.card_insert_of_notMem
/-- Finset.card s 是有限集合 s 的元素个数。 -/
DefinitionDoc Finset.card as "Finset.card" in "有限集合与计数"
NewDefinition Finset.card
