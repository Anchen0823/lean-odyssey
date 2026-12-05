import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 2
Title "只有一项"
Introduction "第一艘船到了，编号为 a，货物数量记为 f a。\n\n`{a}` 是只含 a 的有限集合。即使 f 是未知函数，我们仍然可以知道这份清单的求和结果。"

Statement (f : Nat → Nat) (a : Nat) : (∑ i ∈ ({a} : Finset Nat), f i) = f a := by
  Hint "指标集合只有 a，求和中究竟有几个函数值？"
  Hint (hidden := true) "使用 `simp` 化简单点集合上的求和。"
  simp

Conclusion "只有一个指标时，求和结果就是函数在该点的值。指标 i 是求和内部的变量，并不是固定的额外参数。"
