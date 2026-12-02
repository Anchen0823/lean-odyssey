import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 8
Title "交并吸收"
Introduction "逐元素分析相交后保留下来的条件。"

Statement (s t : Set ℕ) : s ∩ (s ∪ t) = s := by
  Hint "正向读取第一项，反向额外构造并集的左分支。"
  Hint (hidden := true) "反向先用 h 构造 Or.inl h，再与原条件 h 配对。"
  ext x
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, Or.inl h⟩

Conclusion "把集合代数还原成逻辑可以解释吸收律。"

/-- 从 P 的证明构造 P ∨ Q。 -/
TheoremDoc Or.inl as "Or.inl" in "逻辑"
NewTheorem Or.inl
