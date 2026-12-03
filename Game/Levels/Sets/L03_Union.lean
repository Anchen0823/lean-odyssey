import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 3
Title "把成员送入并集"
Introduction "从右边集合的成员证明出发，构造并集成员。\n\n相关练习：[同时属于两个集合](../sets/2)。"

Statement (s t : Set ℕ) (x : ℕ) (ht : x ∈ t) : x ∈ s ∪ t := by
  Hint "并集对应析取。选择与 ht 对应的一侧。输入 `exact Or.inr ht`。"
  Hint (hidden := true) "尝试用 Or.inr 把右分支包装成析取。"
  exact Or.inr ht

Conclusion "使用析取引入可以直接构造并集成员。"
