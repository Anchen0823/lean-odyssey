import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 2
Title "删去一个已知成员"
Introduction "用不含自然数截断减法的形式写出删除后的大小。\n\n相关练习：[新元素使基数增加一](../counting/1)。"

Statement (s : Finset Nat) (a : Nat) (ha : a ∈ s) : (s.erase a).card + 1 = s.card := by
  Hint "从删去 a 的集合重新插入 a，原大小应可恢复。输入 `exact Finset.card_erase_add_one ha`。"
  Hint (hidden := true) "Finset.card_erase_add_one 把被删除的成员计算为一项。"
  exact Finset.card_erase_add_one ha

Conclusion "表达式 card + 1 避免了把空集减一误读为一般整数减法。"

/-- 若 a∈s，删除后的基数加一等于原基数。 -/
TheoremDoc Finset.card_erase_add_one as "Finset.card_erase_add_one" in "组合计数"
NewTheorem Finset.card_erase_add_one
