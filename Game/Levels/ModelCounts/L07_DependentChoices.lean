import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 7
Title "第二步选择数依赖第一步"
Introduction "每个类别有自己的标签数。对所有带类别的标签计数。\n\n相关练习：[删除一个指定编号](../modelcounts/6)。"

Statement (n : ℕ) (size : Fin n → ℕ) : Fintype.card (Σ i : Fin n, Fin (size i)) = ∑ i, size i := by
  Hint "不同类别对应不同大小的纤维。输入 `simp`。"
  Hint (hidden := true) "Fintype.card_sigma 会给出各纤维基数的和。"
  simp

Conclusion "统一乘法公式由各纤维同样大这一特殊情况得到。"

/-- 每个首字段的后续选择数可以不同，所有分支相加。 -/
TheoremDoc Fintype.card_sigma as "Fintype.card_sigma" in "有限集合"
NewTheorem Fintype.card_sigma
