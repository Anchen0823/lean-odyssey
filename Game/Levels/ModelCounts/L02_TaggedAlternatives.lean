import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 2
Title "区分两类互斥的标签"
Introduction "记录要么来自左边表，要么来自右边表。即使两个表有相同的编号，也保留来源标签。\n\n相关练习：[分步选择两个标签](../modelcounts/1)。"

Statement (m n : ℕ) : Fintype.card (Fin m ⊕ Fin n)=m+n := by
  Hint "直和类型的两个构造子区分来源。输入 `simp`。"
  Hint (hidden := true) "用 Fintype.card_sum。"
  simp

Conclusion "加法计数要求在记录中保留互斥的类别。"

/-- 互斥的带标签分支按加法计数。 -/
TheoremDoc Fintype.card_sum as "Fintype.card_sum" in "有限集合"
NewTheorem Fintype.card_sum
