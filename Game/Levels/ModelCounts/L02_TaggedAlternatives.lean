import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 2
Title "区分两类互斥的标签"
Introduction "入口改用两种不同类别的通行证，分别有 m 种和 n 种编号。即使两类恰好使用相同的数字，也必须保留类别信息。\n\n`Fin m ⊕ Fin n` 是带来源标签的和类型，左、右构造子互不混淆，因此可以直接相加计数。"

Statement (m n : ℕ) : Fintype.card (Fin m ⊕ Fin n)=m+n := by
  Hint "把 `Fintype.card_sum` 用于两个编号类型。"
  Hint (hidden := true) "试用 `simp`，将两个有限类型的基数化为 m、n。"
  simp

Conclusion "乘积表示同时作两个选择，和类型表示在两个互斥类别中选择一个。类别标签保证加法计数不会重复。"

/-- 互斥的带标签分支按加法计数。 -/
TheoremDoc Fintype.card_sum as "Fintype.card_sum" in "有限集合"
NewTheorem Fintype.card_sum
