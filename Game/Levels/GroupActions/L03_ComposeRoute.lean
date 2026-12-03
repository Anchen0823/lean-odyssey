import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 3
Title "拼接两段可达路径"
Introduction "从 x 到 y 再从 y 到 z，构造一个群元素把 x 送到 z。"

Statement {G X : Type*} [Group G] [MulAction G X] (x y z : X) (h : y ∈ orbit G x) (k : z ∈ orbit G y) : z ∈ orbit G x := by
  Hint "后执行的操作在乘积左边。"
  Hint (hidden := true) "利用 mul_smul 展开乘积的作用。"
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨b*a,mul_smul _ _ _⟩

Conclusion "从长路径提取一个操作要保持乘法方向。"

/-- 乘积元素的作用等于依次施加两个操作。 -/
TheoremDoc SemigroupAction.mul_smul as "mul_smul" in "群作用与指数"
NewTheorem SemigroupAction.mul_smul
