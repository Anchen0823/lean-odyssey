import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 5
Title "另一个成员的去留"
Introduction "在已知 b 与 a 不同的条件下比较删除前后的成员关系。"

Statement (s : Finset ℕ) (a b : ℕ) (hne : b ≠ a) : b ∈ s.erase a ↔ b ∈ s := by
  Hint "正向提取合取的第二项，反向补上已知的不等条件。"
  Hint (hidden := true) "反向需要把 hne 与成员证明打包为一对。"
  constructor
  · intro h
    exact (Finset.mem_erase.mp h).2
  · intro h
    exact Finset.mem_erase.mpr ⟨hne, h⟩

Conclusion "同一个库引理分别负责拆开和组装成员证明。"
