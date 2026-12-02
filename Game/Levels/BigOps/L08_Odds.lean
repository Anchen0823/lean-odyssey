import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 8
Title "前 n 个奇数的和"
Introduction "证明从 1 开始的前 n 个奇数之和是平方数。"

Statement (n : Nat) : (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  Hint "对 n 归纳；后继分支的新增项是 2*n+1。"
  Hint (hidden := true) "将 Finset.sum_range_succ 与归纳假设一起改写，再整理 (k+1)²。"
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

Conclusion "平方从 k 到 k+1 的增量，正好解释了为什么下一个加数是奇数。"
