import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 8
Title "前 n 个奇数的和"
Introduction "补给站用方形地砖标记仓库面积：从边长 k 的正方形扩成边长 k + 1 时，需要增加一圈由 2k + 1 块组成的 L 形地砖。\n\n目标是证明前 n 个正奇数的和等于 n²。结合刚学过的范围求和递推与自然数归纳，解释这一图形规律为什么对所有 n 成立。"

Statement (n : Nat) : (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  Hint "对 n 归纳。零分支是空和；后继分支用范围求和递推拆出新增项。"
  Hint (hidden := true) "后继分支输入 `rw [Finset.sum_range_succ, ih]`（ih 为归纳假设名），再用 `ring` 比较 k² + 2k + 1 与 (k + 1)²。"
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

Conclusion "第 k + 1 层多出的地砖恰好对应奇数 2k + 1。你将归纳假设、求和拆项和多项式恒等式组合成了一份完整证明。"
