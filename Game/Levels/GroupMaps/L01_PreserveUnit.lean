import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 1
Title "单位元的像"
Introduction "神殿的机关有两套操作系统 G 和 H。守门人用同态 f 将旧系统的操作转换为新系统的操作。\n\n`f : G →* H` 表示乘法同态，类型已经携带保持乘法和单位元的性质。题面中的两个 1 分别属于 G 和 H，而不是普通自然数。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) : f 1 = 1 := by
  Hint "目标是同态对单位元的保持性质，查看 f 已经携带的证据。"
  Hint (hidden := true) "`exact f.map_one`。"
  exact f.map_one

Conclusion "单位元在同态下仍是单位元。Lean 能从 f 的输入和输出类型推断两个 1 所属的群，不需要另外标注。"

/-- 群同态把源群的单位元送到目标群的单位元。 -/
TheoremDoc map_one as "map_one" in "群同态"
NewTheorem map_one
