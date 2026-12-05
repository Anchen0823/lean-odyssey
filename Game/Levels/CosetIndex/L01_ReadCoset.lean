import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 1
Title "从陪集读取成员检验"
Introduction "对称神殿中，档案员不再逐个区分所有群元素，而是以子群 H 为标准，将它们归入左陪集。\n\n`G ⧸ H` 在这里是左陪集构成的类型。将群元素 x 转入这个类型，得到以 x 为代表元的陪集。两个代表元给出同一个左陪集，恰好意味着相对元素 x⁻¹*y 属于 H。"

Statement {G : Type*} [Group G] (H : Subgroup G) (x y : G) : (x : G ⧸ H)=(y : G ⧸ H) ↔ x⁻¹*y ∈ H := by
  Hint "检查 `QuotientGroup.eq` 的两个方向，比较其相对元素的乘法顺序。"
  Hint (hidden := true) "`exact QuotientGroup.eq`。"
  exact QuotientGroup.eq

Conclusion "左陪集把群元素按子群划分成等价类。仅有子群就足以定义陪集类型；如果要进一步使它成为商群，还需要正规性条件。"

/-- 两个左陪集相等当且仅当相对位移落在子群中。 -/
TheoremDoc QuotientGroup.eq as "QuotientGroup.eq" in "群作用与指数"
NewTheorem QuotientGroup.eq
