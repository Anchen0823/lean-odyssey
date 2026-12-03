import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 1
Title "单位元的像"
Introduction "识别同态 f 的源群与目标群，确定两个单位元各属于哪里。\n\n相关练习：[把两种性质配对](../functions/8)。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) : f 1 = 1 := by
  Hint "目标中的 1 分属两个群。用同态在单位元上的性质连接它们。输入 `exact f.map_one`。"
  Hint (hidden := true) "在目标上使用 exact f.map_one。"
  exact f.map_one

Conclusion "Lean 根据 f 的定义域和值域推断两个单位元的类型。"

/-- 群同态把源群的单位元送到目标群的单位元。 -/
TheoremDoc map_one as "map_one" in "群同态"
NewTheorem map_one
