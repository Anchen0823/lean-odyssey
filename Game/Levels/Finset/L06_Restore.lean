import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 6
Title "删除之后再放回"
Introduction "对任意 b 比较两侧的成员资格，证明恢复原集合。\n\n输入 `ext b`，集合相等就变成逐个比较 b 的成员资格。稍后用 `by_cases h : b = a` 分成相等与不等两种情况。在相等分支，`subst b` 会用 a 代替 b。`simp [h]` 的方括号告诉 Lean 化简时额外使用哪条事实。每次只输入一行，留意目标的变化。\n\n相关练习：[另一个成员的去留](../finset/5)。"

Statement (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) : insert a (s.erase a) = s := by
  Hint "用 ext 把集合相等变成成员等价。单独考虑 b 就是 a 的情况。输入 `ext b`。"
  Hint (hidden := true) "当 b ≠ a 时，成员条件 b ≠ a ∧ b ∈ s 可简化为 b ∈ s。"
  ext b
  Hint "假如 {b} 恰好等于 a，插回去就能找回它。输入 `by_cases h : {b} = a`，把这种情形和其余元素分开。"
  by_cases h : b = a
  · Hint "这支有等式 {h}。输入 `subst {b}`，等式会消去 {b}。"
    subst b
    Hint "化简时要用到 a 原来就在 s 的证据 {ha}。方括号里可以放这个假设。输入 `simp [{ha}]`。"
    simp [ha]
  · Hint "这支有 {h} 说明两个元素不同。用 `simp` 时，把插入、删除的成员规则和这个假设都放在同一对方括号里，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `simp [Finset.mem_insert, Finset.mem_erase, {h}]`。"
    simp [Finset.mem_insert, Finset.mem_erase, h]

Conclusion "外延性把集合等式化成逐元素问题；原先的成员假设保证能恢复原集合。"

NewTactic ext by_cases subst simp
