import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 7
Title "复合同态的核"
Introduction "神殿的操作转换经过 G → H → K 两个阶段。档案员想知道哪些源操作最终没有留下任何效果。\n\n`g.comp f` 是先 f 后 g 的复合同态。判断 x 是否在复合的核中，与判断中间结果 f x 是否在第二个同态的核中，其实是同一件事。"

Statement {G H K : Type*} [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) (x : G) : x ∈ (g.comp f).ker ↔ f x ∈ g.ker := by
  Hint "分别展开核成员条件。两侧最终是否都在要求 `g (f x) = 1`？"
  Hint (hidden := true) "尝试 `rfl`，复合同态的求值与核成员条件按定义相同。"
  rfl

Conclusion "复合同态的核是 g 的核在 f 下的原像。这与函数之城的复合原像规律呼应，不需要两段同态都是单射。"
