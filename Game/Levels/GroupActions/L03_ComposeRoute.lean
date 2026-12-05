import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 3
Title "拼接两段可达路径"
Introduction "探险者先将机关从 x 调整到 y，再从 y 调整到 z。维修师希望用一次群操作代替这两段路径。\n\n如果第一步使用 a，第二步使用 b，那么实际作用是 b • (a • x)。注意 `mul_smul` 将乘积 b*a 的作用展开为这个顺序。"

Statement {G X : Type*} [Group G] [MulAction G X] (x y z : X) (h : y ∈ orbit G x) (k : z ∈ orbit G y) : z ∈ orbit G x := by
  Hint "分别从 h、k 中提取群元素 a、b，并替换中间状态和最终状态。"
  Hint (hidden := true) "取 `b*a` 作为见证，使用 `mul_smul _ _ _` 证明它的作用结果。"
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨b*a,mul_smul _ _ _⟩

Conclusion "群作用的可达路径可以拼接，所以可达关系具有传递性。非交换群中尤其需要注意：后执行的操作出现在乘积的左侧。"

/-- 乘积元素的作用等于依次施加两个操作。 -/
TheoremDoc SemigroupAction.mul_smul as "mul_smul" in "群作用与指数"
NewTheorem SemigroupAction.mul_smul
