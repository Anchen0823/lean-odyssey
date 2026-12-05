import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 5
Title "两集合计数中的重复项"
Introduction "两个仓库分别报送了货物种类清单 s、t，其中有些编号在两份清单中重复出现。直接把两个基数相加，就会把交集里的货物算两次。\n\n目标使用容斥公式的加法版本：并集基数加交集基数，等于两个集合的基数之和。"

Statement (s t : Finset Nat) : (s ∪ t).card + (s ∩ t).card = s.card + t.card := by
  Hint "考虑只属于一份清单的元素和同时属于两份清单的元素。它们在等式两边各被计数几次？"
  Hint (hidden := true) "使用 `Finset.card_union_add_card_inter s t` 提供这个计数恒等式。"
  exact Finset.card_union_add_card_inter s t

Conclusion "两边都将公共元素计算两次，将其余元素计算一次。容斥原理的核心是纠正重数，而不仅是记住一个减法公式。"

/-- 并集与交集的基数之和等于两个集合基数之和。 -/
TheoremDoc Finset.card_union_add_card_inter as "Finset.card_union_add_card_inter" in "组合计数"
NewTheorem Finset.card_union_add_card_inter
