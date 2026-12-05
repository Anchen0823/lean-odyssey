import Game.Metadata
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

World "GroupMaps"
Level 9
Title "挑战：求直积投影的核"
Introduction "神殿有一台设备记录一对群元素，却只报告第一个坐标。工程师希望准确描述哪些输入在设备看来没有效果。\n\n这是本世界的独立挑战。`MonoidHom.fst G H` 表示直积群到第一分量的投影，请证明其核满足题面的存在性刻画。"

Statement {G H : Type*} [Group G] [Group H] (p : G × H) : p ∈ (MonoidHom.fst G H).ker ↔ ∃ h : H, p = (1, h) := by
  change p.1 = 1 ↔ _
  constructor
  · intro h
    exact ⟨p.2, Prod.ext h rfl⟩
  · intro member
    rcases member with ⟨h, rfl⟩
    rfl

Conclusion "投影的核由所有第一坐标为 1 的有序对组成。第二个坐标可以自由变化，因此设备无法辨认这一部分信息。"

/-- 分别证明两个坐标相等即可判断有序对相等。 -/
TheoremDoc Prod.ext as "Prod.ext" in "群同态"
NewTheorem Prod.ext
