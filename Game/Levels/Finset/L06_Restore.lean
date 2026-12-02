import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 6
Title "删除之后再放回"
Introduction "对任意 b 比较两侧的成员资格，证明恢复原集合。"

Statement (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) : insert a (s.erase a) = s := by
  Hint "用 ext 把集合相等变成成员等价。单独考虑 b 就是 a 的情况。"
  Hint (hidden := true) "当 b ≠ a 时，成员条件 b ≠ a ∧ b ∈ s 可简化为 b ∈ s。"
  ext b
  by_cases h : b = a
  · subst b
    simp [ha]
  · simp [Finset.mem_insert, Finset.mem_erase, h]

Conclusion "外延性把集合等式化成逐元素问题；原先的成员假设保证能恢复原集合。"

NewTactic ext by_cases subst simp
