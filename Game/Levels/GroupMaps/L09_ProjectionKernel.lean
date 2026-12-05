import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

World "GroupMaps"
Level 9
Title "挑战：求直积投影的核"
Introduction "投影忘记第二个坐标。求它的核，证明核恰好由第一坐标为单位元的所有点组成。\n\n输入是有两个坐标的点。留意结论究竟约束其中哪一个坐标。 需要回看相关练习时，可打开[复合同态的核](../groupmaps/7)。"

Statement {G H : Type*} [Group G] [Group H] (p : G × H) : p ∈ (MonoidHom.fst G H).ker ↔ ∃ h : H, p = (1, h) := by
  change p.1 = 1 ↔ _
  constructor
  · intro h
    exact ⟨p.2, Prod.ext h rfl⟩
  · intro member
    rcases member with ⟨h, rfl⟩
    rfl

Conclusion "第二个坐标可以任意变化而保持像不变，这解释了投影丢失的信息。"

/-- 分别证明两个坐标相等即可判断有序对相等。 -/
TheoremDoc Prod.ext as "Prod.ext" in "群同态"
NewTheorem Prod.ext
