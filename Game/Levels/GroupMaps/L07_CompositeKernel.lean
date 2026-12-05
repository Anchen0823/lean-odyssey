import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 7
Title "复合同态的核"
Introduction "沿着两段同态追踪 x，判断复合之后是否到达单位元。\n\n相关练习：[两个输入何时具有相同的像](../groupmaps/6)。"

Statement {G H K : Type*} [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) (x : G) : x ∈ (g.comp f).ker ↔ f x ∈ g.ker := by
  Hint "复合映射的值是 g (f x)。在右侧判断 f x 是否属于 g 的核。输入 `rfl`。"
  Hint (hidden := true) "展开两侧成员条件后，MonoidHom.comp_apply 给出相同表达式。"
  rfl

Conclusion "复合的核就是第二个核在第一个同态下的原像。"
