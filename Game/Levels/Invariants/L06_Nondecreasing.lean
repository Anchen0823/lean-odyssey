import Game.Metadata

World "Invariants"
Level 6
Title "从一步增长到全程下界"
Introduction "用相邻项的次序证明初项是整条轨道的下界。\n\n相关练习：[每两步回到原值](../invariants/5)。"

Statement (u : Nat → Nat) (step : ∀ k, u k ≤ u (k + 1)) (n : Nat) : u 0 ≤ u n := by
  Hint "用归纳假设界住第 k 项，再接上新的一步。输入 `induction n`。"
  Hint (hidden := true) "Nat.le_trans 的中间项取 u k。"
  induction n with
  | zero =>
    Hint (strict := true) "这一步可用 `Nat.le_refl`。自然数不大于自身。输入 `exact Nat.le_refl _`。"
    exact Nat.le_refl _
  | succ k ih =>
    Hint (strict := true) "这一步可用 `Nat.le_trans`。将两段自然数的上界连起来。"
    Hint (strict := true) (hidden := true) "输入 `exact Nat.le_trans {ih} (step {k})`。"
    exact Nat.le_trans ih (step k)

Conclusion "局部单调条件沿路径串联起来。"

/-- 自然数不大于自身。 -/
TheoremDoc Nat.le_refl as "Nat.le_refl" in "自然数与整除"
/-- 将两段自然数的上界连起来。 -/
TheoremDoc Nat.le_trans as "Nat.le_trans" in "自然数与整除"
NewTheorem Nat.le_refl Nat.le_trans
