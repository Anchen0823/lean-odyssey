import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 7
Title "交换交集两边"
Introduction "通过逐元素等价证明两个集合相等。"

Statement (s t : Set ℕ) : s ∩ t = t ∩ s := by
  Hint "对元素使用 ext，然后交换合取的左右两项。"
  Hint (hidden := true) "正、反向都可交换假设中的两个投影。"
  ext x
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

Conclusion "谓词集合和有限集合都支持外延证明。"
