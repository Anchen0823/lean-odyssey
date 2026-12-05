import Game.Metadata

World "Invariants"
Level 6
Title "从一步增长到全程下界"
Introduction "一台计数器每天的读数只会增加或保持不变，但增量并不固定。记录员想证明任意一天都不会低于初始读数。\n\n与前面证明相等不同，这次要沿着归纳假设传递不等式。"

Statement (u : Nat → Nat) (step : ∀ k, u k ≤ u (k + 1)) (n : Nat) : u 0 ≤ u n := by
  Hint "零分支需要 u 0 ≤ u 0；后继分支已有 u 0 ≤ u k 和 u k ≤ u (k + 1)。"
  Hint (hidden := true) "用 `Nat.le_refl _` 解决基例，后继分支使用 `Nat.le_trans ih (step k)`。"
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (step k)

Conclusion "相邻项不减可以推出初项是所有项的下界。每一步只需将已有的全程下界与新的一步不等式连接起来。"

/-- 自然数不大于自身。 -/
TheoremDoc Nat.le_refl as "Nat.le_refl" in "自然数与整除"
/-- 将两段自然数的上界连起来。 -/
TheoremDoc Nat.le_trans as "Nat.le_trans" in "自然数与整除"
NewTheorem Nat.le_refl Nat.le_trans
