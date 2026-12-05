import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 2
Title "删去一个已知成员"
Introduction "管理员从货单中撤掉一件确定存在的货物 a。新的种类数再加一，应该等于原来的种类数。\n\n这里没有将目标写成自然数减一，因为自然数减法在零处会截断。加法形式能更直接地表达原集合与删除后集合之间的关系。"

Statement (s : Finset Nat) (a : Nat) (ha : a ∈ s) : (s.erase a).card + 1 = s.card := by
  Hint "题面已保证 a ∈ s。寻找将删除后的基数加一与原基数联系起来的定理。"
  Hint (hidden := true) "`Finset.card_erase_add_one ha` 给出当前等式。"
  exact Finset.card_erase_add_one ha

Conclusion "已知删除的是原成员，基数才会减少一。将减法计数改写成加法等式，有时能避免自然数减法的边界问题。"

/-- 若 a∈s，删除后的基数加一等于原基数。 -/
TheoremDoc Finset.card_erase_add_one as "Finset.card_erase_add_one" in "组合计数"
NewTheorem Finset.card_erase_add_one
