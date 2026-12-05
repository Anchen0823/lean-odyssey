import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker

World "GroupMaps"
Level 3
Title "核的成员条件"
Introduction "有些旧系统的操作经过转换后，在新系统中完全没有效果。守门人把所有这类操作组成的集合称为 f 的核。\n\n群同态的核 `f.ker` 是源群中的子群。一个元素 x 属于核，恰好意味着它被映到目标群的单位元。"

Statement {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) : x ∈ f.ker ↔ f x = 1 := by
  Hint "目标左侧是源群中的成员关系，右侧是目标群中的等式。寻找连接二者的双向定理。"
  Hint (hidden := true) "`exact MonoidHom.mem_ker`。"
  exact MonoidHom.mem_ker

Conclusion "群同态的核与线性映射的核思想相同：它们都描述被映射抹去的信息，只是这里的中性元素写作 1，而不是 0。"

/-- 群同态的核由像为单位元的元素组成。 -/
TheoremDoc MonoidHom.mem_ker as "MonoidHom.mem_ker" in "群同态"
NewTheorem MonoidHom.mem_ker
