import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 4
Title "范围上界的下一项"
Introduction "将前 n+1 项的和拆成前 n 项与最后一项。\n\n相关练习：[插入新指标](../bigops/3)。"

Statement (f : Nat → Nat) (n : Nat) : (∑ i ∈ Finset.range (n + 1), f i) = (∑ i ∈ Finset.range n, f i) + f n := by
  Hint "range n 只含小于 n 的自然数。新出现的指标是 n。输入 `exact Finset.sum_range_succ f n`。"
  Hint (hidden := true) "向 Finset.sum_range_succ 依次提供 f 和 n。"
  exact Finset.sum_range_succ f n

Conclusion "范围上界是开端点，最后一项的下标比上界小一。"

/-- 把半开范围末尾的新项拆出来。 -/
TheoremDoc Finset.sum_range_succ as "Finset.sum_range_succ" in "有限和与计数"
NewTheorem Finset.sum_range_succ

/-- 从零开始、小于 n 的所有自然数组成的有限集。 -/
DefinitionDoc Finset.range as "Finset.range" in "有限集合与计数"
NewDefinition Finset.range
