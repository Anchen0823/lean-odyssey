import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 2
Title "只有一项"
Introduction "理解求和指标与函数参数的关系。\n\n相关练习：[没有项时的和](../bigops/1)。"

Statement (f : Nat → Nat) (a : Nat) : (∑ i ∈ ({a} : Finset Nat), f i) = f a := by
  Hint "集合里只有 a，函数只在这个点取值。输入 `simp`。"
  Hint (hidden := true) "可以让 simp 按单点集合的求和规则计算。"
  simp

Conclusion "求和指标是局部变量；集合决定哪些值会出现。"
