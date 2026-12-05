import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 6
Title "没有重复时直接相加"
Introduction "管理员将货物重新分组，保证两份清单完全没有重复编号。此时汇总种类数，是否可以直接相加？\n\n`Disjoint s t` 表示两个集合没有公共元素。回想上一关的容斥公式：交集的基数现在为零。"

Statement (s t : Finset Nat) (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := by
  Hint "这次有 h : Disjoint s t，容斥公式中的交集项消失。寻找直接给出不交并集基数的定理。"
  Hint (hidden := true) "`exact Finset.card_union_of_disjoint h`。"
  exact Finset.card_union_of_disjoint h

Conclusion "不相交时可以直接相加。实际使用加法计数前，应检查分类条件是否互斥；否则可能得到重复计数的结果。"

/-- 两个不交有限集的并可按加法计数。 -/
TheoremDoc Finset.card_union_of_disjoint as "Finset.card_union_of_disjoint" in "组合计数"
NewTheorem Finset.card_union_of_disjoint

/-- 两部分在相应格中的交为底元，在有限集合上表示没有公共点。 -/
DefinitionDoc Disjoint as "Disjoint" in "有限集合与计数"
NewDefinition Disjoint
