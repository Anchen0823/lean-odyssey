import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 3
Title "拼接两段可达路径"
Introduction "从 x 到 y 再从 y 到 z，构造一个群元素把 x 送到 z。\n\n相关练习：[从可达操作恢复起点](../groupactions/2)。"

Statement {G X : Type*} [Group G] [MulAction G X] (x y z : X) (h : y ∈ orbit G x) (k : z ∈ orbit G y) : z ∈ orbit G x := by
  Hint "后执行的操作在乘积左边。输入 `obtain ⟨a,rfl⟩ := h`。"
  Hint (hidden := true) "利用 mul_smul 展开乘积的作用。"
  obtain ⟨a,rfl⟩ := h
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨b,rfl⟩ := k`。"
  obtain ⟨b,rfl⟩ := k
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{b}*{a},mul_smul _ _ _⟩`。"
  exact ⟨b*a,mul_smul _ _ _⟩

Conclusion "从长路径提取一个操作要保持乘法方向。"

/-- 乘积元素的作用等于依次施加两个操作。 -/
TheoremDoc SemigroupAction.mul_smul as "mul_smul" in "群作用与指数"
NewTheorem SemigroupAction.mul_smul
