import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 1
Title "从陪集读取成员检验"
Introduction "给定 H 和两个元素 x、y，将它们代表相同左陪集的条件写成一次子群成员检验。\n\n相关练习：[计数状态与稳定操作](../groupactions/7)、[复合同态的核](../groupmaps/7)。"

Statement {G : Type*} [Group G] (H : Subgroup G) (x y : G) : (x : G ⧸ H)=(y : G ⧸ H) ↔ x⁻¹*y ∈ H := by
  Hint "左陪集的代表元允许在右侧乘 H 中的元素。输入 `exact QuotientGroup.eq`。"
  Hint (hidden := true) "检查相对位移 x⁻¹*y。"
  exact QuotientGroup.eq

Conclusion "此处只需子群，陪集集合本身即可使用。"

/-- 两个左陪集相等当且仅当相对位移落在子群中。 -/
TheoremDoc QuotientGroup.eq as "QuotientGroup.eq" in "群作用与指数"
NewTheorem QuotientGroup.eq
