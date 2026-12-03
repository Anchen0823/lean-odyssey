import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 3
Title "核的成员条件"
Introduction "把子群成员关系翻译为目标群中的等式。\n\n相关练习：[乘积取逆的次序](../groupmaps/2)。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) : x ∈ f.ker ↔ f x = 1 := by
  Hint "核由所有被映到目标群单位元的元素组成。输入 `exact MonoidHom.mem_ker`。"
  Hint (hidden := true) "MonoidHom.mem_ker 给出这两个命题之间的双向蕴含。"
  exact MonoidHom.mem_ker

Conclusion "成员条件把子群题改写为群运算题。"

/-- 群同态的核由像为单位元的元素组成。 -/
TheoremDoc MonoidHom.mem_ker as "MonoidHom.mem_ker" in "群同态"
NewTheorem MonoidHom.mem_ker
