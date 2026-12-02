import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 2
Title "同时属于两个集合"
Introduction "把两个成员证明装入一个交集成员证明。"

Statement (s t : Set ℕ) (x : ℕ) (hs : x ∈ s) (ht : x ∈ t) : x ∈ s ∩ t := by
  Hint "交集成员关系可以按合取构造。"
  Hint (hidden := true) "用 ⟨hs, ht⟩ 把左右两个成员条件配对。"
  exact ⟨hs, ht⟩

Conclusion "交集保留了两个条件，提取时仍可使用 .1 和 .2。"
