import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 6
Title "删除之后再放回"
Introduction "临行前，管理员决定把撤回的货物 a 放回清单。幸好 `ha : a ∈ s` 证明它原本就在。\n\n证明两张集合清单相等，不必比较打印顺序，只需证明每个编号在两边的成员资格相同。分别考虑它是 a 和不是 a 的情况。"

Statement (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) : insert a (s.erase a) = s := by
  Hint "用 `ext b` 把等式改写成关于 b 的成员等价，再按 b = a 是否成立分情况。"
  Hint (hidden := true) "当 b = a 时用 `subst b` 和 `simp [ha]`；否则试试 `simp [Finset.mem_insert, Finset.mem_erase, h]`，其中 h 是分情况后的不等假设。"
  ext b
  by_cases h : b = a
  · subst b
    simp [ha]
  · simp [Finset.mem_insert, Finset.mem_erase, h]

Conclusion "清单恢复如初，船可以出港了。`ext` 将集合等式变成逐元素的成员等价，`by_cases` 帮你处理不同情况。普通集合也可以这样证明。"

NewTactic ext by_cases subst simp
