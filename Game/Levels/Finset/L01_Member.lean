import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 1
Title "集合里的一个数"
Introduction "读懂成员关系：a 是自然数，s 是由自然数组成的有限集合。"

Statement (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) : a ∈ s := by
  Hint "比较目标与上下文中 ha 的完整类型。"
  Hint (hidden := true) "`exact` 后可以写与目标同类型的局部假设名称。"
  exact ha

Conclusion "成员关系本身是可以传递的证明。"

NewDefinition Finset
