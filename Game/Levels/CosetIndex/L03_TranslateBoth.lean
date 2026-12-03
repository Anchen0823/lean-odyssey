import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 3
Title "同时平移两个代表元"
Introduction "把两个代表元在左侧同时乘 g，证明不会改变它们是否属于同一陪集。\n\n相关练习：[改变代表元而保持左陪集](../cosetindex/2)。"

Statement {G : Type*} [Group G] (H : Subgroup G) (g a b : G) : ((g*a : G) : G ⧸ H)=((g*b : G) : G ⧸ H) ↔ (a : G ⧸ H)=(b : G ⧸ H) := by
  Hint "左平移可以用它的逆撤销。输入 `exact QuotientGroup.mk_mul_left_cancel_iff`。"
  Hint (hidden := true) "展开相对位移后，g 的逆与 g 抵消。"
  exact QuotientGroup.mk_mul_left_cancel_iff

Conclusion "左平移作用在陪集上，独立于代表元的选择。"

/-- 同时左乘一个固定元素不会改变两个陪集是否相等。 -/
TheoremDoc QuotientGroup.mk_mul_left_cancel_iff as "QuotientGroup.mk_mul_left_cancel_iff" in "群作用与指数"
NewTheorem QuotientGroup.mk_mul_left_cancel_iff
