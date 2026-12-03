import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 6
Title "没有重复时直接相加"
Introduction "检查容斥公式在交集为空时如何化简。\n\n相关练习：[两集合计数中的重复项](../counting/5)。"

Statement (s t : Finset Nat) (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := by
  Hint "交集的基数为零，重复计数项消失。输入 `exact Finset.card_union_of_disjoint h`。"
  Hint (hidden := true) "可直接用 Finset.card_union_of_disjoint，并将 h 作为参数。"
  exact Finset.card_union_of_disjoint h

Conclusion "实际计数前，需要检查分类之间是否重叠。"

/-- 两个不交有限集的并可按加法计数。 -/
TheoremDoc Finset.card_union_of_disjoint as "Finset.card_union_of_disjoint" in "组合计数"
NewTheorem Finset.card_union_of_disjoint

/-- 两部分在相应格中的交为底元，在有限集合上表示没有公共点。 -/
DefinitionDoc Disjoint as "Disjoint" in "有限集合与计数"
NewDefinition Disjoint
