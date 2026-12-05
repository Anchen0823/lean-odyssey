import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 4
Title "包含且同样大"
Introduction "登记员认为清单 s 是清单 t 的子集，却发现 t 的种类数不超过 s。他想知道两份清单是否其实完全相同。\n\n对有限集合，真包含一定会使元素个数严格增加，因此包含与反向的基数不等式结合，可以推出集合相等。"

Statement (s t : Finset Nat) (hst : s ⊆ t) (hcard : t.card ≤ s.card) : s = t := by
  Hint "假设 s 真包含于 t，那么 t 的基数应该比 s 大。已有的 hcard 排除了这种情形。"
  Hint (hidden := true) "`Finset.eq_of_subset_of_card_le hst hcard` 将包含和基数条件组合成相等证明。"
  exact Finset.eq_of_subset_of_card_le hst hcard

Conclusion "有限性在这里至关重要。以后研究无限旅馆时，你会看到无限集合的真子集仍可能和原集合等势。"

/-- 包含关系配合反向的基数不等式可以判定相等。 -/
TheoremDoc Finset.eq_of_subset_of_card_le as "Finset.eq_of_subset_of_card_le" in "组合计数"
NewTheorem Finset.eq_of_subset_of_card_le
