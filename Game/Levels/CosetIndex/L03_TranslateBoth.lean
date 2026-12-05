import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 3
Title "同时平移两个代表元"
Introduction "维修师要对两份陪集记录同时进行左平移，也就是分别将 a、b 左乘同一个群元素 g。他希望这个操作不会破坏两份记录之间的相等关系。\n\n左平移可由左乘 g⁻¹ 撤销。展开陪集判据时，共同的 g 及其逆元也会抵消，因此相对元素保持不变。"

Statement {G : Type*} [Group G] (H : Subgroup G) (g a b : G) : ((g*a : G) : G ⧸ H)=((g*b : G) : G ⧸ H) ↔ (a : G ⧸ H)=(b : G ⧸ H) := by
  Hint "寻找同时左乘后判断陪集相等的消去定理。"
  Hint (hidden := true) "`exact QuotientGroup.mk_mul_left_cancel_iff`。"
  exact QuotientGroup.mk_mul_left_cancel_iff

Conclusion "左乘操作能够在陪集类型上良好定义，因为它不依赖代表元的具体选取。这为群作用于陪集提供了基础。"

/-- 同时左乘一个固定元素不会改变两个陪集是否相等。 -/
TheoremDoc QuotientGroup.mk_mul_left_cancel_iff as "QuotientGroup.mk_mul_left_cancel_iff" in "群作用与指数"
NewTheorem QuotientGroup.mk_mul_left_cancel_iff
