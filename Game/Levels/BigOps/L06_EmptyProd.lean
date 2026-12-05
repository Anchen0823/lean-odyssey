import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 6
Title "没有因子时的积"
Introduction "管理员改为记录一系列缩放因子。仪器尚未执行任何缩放时，应该保持原值，而不是将读数变为零。\n\n`∏ i ∈ s, f i` 是有限乘积。与空和对应，空积应当是乘法单位元 1。"

Statement (f : Nat → Nat) : (∏ i ∈ (∅ : Finset Nat), f i) = 1 := by
  Hint "空乘积的值乘上第一个因子后，应当恰好得到那个因子。什么数满足这个要求？"
  Hint (hidden := true) "用 `simp` 化简空集合上的乘积。"
  simp

Conclusion "空积取 1 与空和取 0 遵循同一原则：用不会改变其他项的单位元作为初始值。"
