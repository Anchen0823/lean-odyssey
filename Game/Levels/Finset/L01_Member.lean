import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 1
Title "集合里的一个数"
Introduction "读懂成员关系：a 是自然数，s 是由自然数组成的有限集合。\n\n`ha : a ∈ s` 读作“ha 是 a 属于 s 的证明”。看右侧目标，再在左侧假设中找完全相同的式子。用 `exact` 加上那份证明的名字提交。\n\n相关练习：[把假设交还给目标](../logic/1)。"

Statement (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) : a ∈ s := by
  Hint "比较目标与上下文中 ha 的完整类型。输入 `exact ha`。"
  Hint (hidden := true) "`exact` 后可以写与目标同类型的局部假设名称。"
  exact ha

Conclusion "成员关系本身是可以传递的证明。"

NewDefinition Finset
