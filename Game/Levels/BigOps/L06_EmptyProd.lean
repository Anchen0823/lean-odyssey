import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 6
Title "没有因子时的积"
Introduction "将空和的思想迁移到乘法。\n\n相关练习：[把逐点加法拆开求和](../bigops/5)。"

Statement (f : Nat → Nat) : (∏ i ∈ (∅ : Finset Nat), f i) = 1 := by
  Hint "选择一个不会改变任何后续因子的起始值。输入 `simp`。"
  Hint (hidden := true) "在乘法下起同样作用的单位元是 1。"
  simp

Conclusion "空积等于一，因而在加入第一个因子时仍然得到该因子。"
