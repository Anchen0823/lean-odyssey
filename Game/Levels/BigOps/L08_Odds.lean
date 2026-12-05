import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 8
Title "前 n 个奇数的和"
Introduction "证明从 1 开始的前 n 个奇数之和是平方数。\n\n相关练习：[再乘上一个因子](../bigops/7)。"

Statement (n : Nat) : (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  Hint "对 n 归纳；后继分支的新增项是 2*n+1。输入 `induction n`。"
  Hint (hidden := true) "将 Finset.sum_range_succ 与归纳假设一起改写，再整理 (k+1)²。"
  induction n with
  | zero =>
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp`。"
    simp
  | succ k ih =>
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [Finset.sum_range_succ, {ih}]`。"
    rw [Finset.sum_range_succ, ih]
    Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
    ring

Conclusion "平方从 k 到 k+1 的增量，正好解释了为什么下一个加数是奇数。"
