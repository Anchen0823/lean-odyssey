import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 6
Title "差集中的排除条件"
Introduction "从差集成员中取出不属于右侧集合的条件。\n\n相关练习：[组合两次包含](../sets/5)。"

Statement (s t : Set ℕ) (x : ℕ) (h : x ∈ s \ t) : x ∉ t := by
  Hint "差集成员是原集合成员和排除条件的合取。输入 `exact h.2`。"
  Hint (hidden := true) "投影 h.2 就是关于右边集合的否定证明。"
  exact h.2

Conclusion "删除一个元素可以推广为排除整个集合。"
