import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 3
Title "插入新指标"
Introduction "在不重复的条件下从和中拆出新增项。\n\n相关练习：[只有一项](../bigops/2)。"

Statement (s : Finset Nat) (a : Nat) (ha : a ∉ s) (f : Nat → Nat) : (∑ i ∈ insert a s, f i) = f a + ∑ i ∈ s, f i := by
  Hint "Finset.sum_insert 的条件说明这个元素之前没有被计入。输入 `rw [Finset.sum_insert ha]`。"
  Hint (hidden := true) "尝试 rw [Finset.sum_insert ha]。"
  rw [Finset.sum_insert ha]

Conclusion "若元素原本已在集合中，插入不会增加一项。"

/-- 插入未出现的指标后，将它的函数值加到旧和上。 -/
TheoremDoc Finset.sum_insert as "Finset.sum_insert" in "有限和与计数"
NewTheorem Finset.sum_insert
