import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 1
Title "没有项时的和"
Introduction "从零个加数的情形认识有限求和符号。\n\n相关练习：[倍数带来了见证](../natural/8)。"

Statement (f : Nat → Nat) : (∑ i ∈ (∅ : Finset Nat), f i) = 0 := by
  Hint "空和等于加法单位元。输入 `simp`。"
  Hint (hidden := true) "尝试 simp，检查有限集合为空的情形如何消去。"
  simp

Conclusion "0 是加入第一项之前的初值。"
