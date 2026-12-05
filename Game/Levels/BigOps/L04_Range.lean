import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 4
Title "范围上界的下一项"
Introduction "管理员开始给船只依次编号：0、1、2，直到 n - 1。新船 n 到来后，旧账目应当再加一项。\n\n`Finset.range n` 不含 n；它包含 0 到 n - 1。`range (n + 1)` 恰好多出编号 n。"

Statement (f : Nat → Nat) (n : Nat) : (∑ i ∈ Finset.range (n + 1), f i) = (∑ i ∈ Finset.range n, f i) + f n := by
  Hint "比较 `Finset.range n` 与 `Finset.range (n + 1)`，新增下标是什么？"
  Hint (hidden := true) "`exact Finset.sum_range_succ f n` 可以将范围求和的递推公式用于当前目标。"
  exact Finset.sum_range_succ f n

Conclusion "这是有限求和最常用的递推式之一。做归纳时，可以把 n + 1 项的总和拆成 n 项的总和和新增的最后一项。"

/-- 把半开范围末尾的新项拆出来。 -/
TheoremDoc Finset.sum_range_succ as "Finset.sum_range_succ" in "有限和与计数"
NewTheorem Finset.sum_range_succ

/-- 从零开始、小于 n 的所有自然数组成的有限集。 -/
DefinitionDoc Finset.range as "Finset.range" in "有限集合与计数"
NewDefinition Finset.range
