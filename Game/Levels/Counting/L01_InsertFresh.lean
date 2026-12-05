import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 1
Title "新元素使基数增加一"
Introduction "群岛的仓库开始统计货物种类，而不仅是记录哪些货物存在。\n\n`Finset.card s` 表示有限集合 s 的元素个数。新货物 a 原本不在 s 中，插入后种类数应当增加一；若它原本已在集合里，则不能使用这条计数公式。"

Statement (s : Finset Nat) (a : Nat) (ha : a ∉ s) : (insert a s).card = s.card + 1 := by
  Hint "查看 `Finset.card_insert_of_notMem` 需要什么前提。上下文中的 ha 是否满足？"
  Hint (hidden := true) "输入 `exact Finset.card_insert_of_notMem ha`。"
  exact Finset.card_insert_of_notMem ha

Conclusion "计数首先要确认是否有重复。`ha : a ∉ s` 正是增加一个新元素所需的条件，而不是可有可无的假设。"

/-- 计算插入一个新成员后的有限集合基数。 -/
TheoremDoc Finset.card_insert_of_notMem as "Finset.card_insert_of_notMem" in "组合计数"
NewTheorem Finset.card_insert_of_notMem
/-- Finset.card s 是有限集合 s 的元素个数。 -/
DefinitionDoc Finset.card as "Finset.card" in "有限集合与计数"
NewDefinition Finset.card
