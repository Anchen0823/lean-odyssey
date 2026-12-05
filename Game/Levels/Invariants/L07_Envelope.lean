import Game.Metadata

World "Invariants"
Level 7
Title "估计线性增长的上界"
Introduction "修理师无法保证计数器每天增加多少，只知道每天最多增加 2，且初值不超过 c。调度员需要一条对所有天数都有效的上界。\n\n目标 `u n ≤ c + 2 * n` 是随时间增长的预算。后继步骤先用单步上界，再将归纳假设两边加上 2。"

Statement (u : Nat → Nat) (c : Nat) (start : u 0 ≤ c) (step : ∀ k, u (k + 1) ≤ u k + 2) (n : Nat) : u n ≤ c + 2 * n := by
  Hint "对 n 归纳。后继分支的目标比 ih 的右侧多 2，应该如何修改 ih？"
  Hint (hidden := true) "`Nat.add_le_add_right ih 2` 给出加二后的不等式，再用 `Nat.le_trans (step k)` 接上它。"
  induction n with
  | zero => exact start
  | succ k ih =>
    exact Nat.le_trans (step k) (Nat.add_le_add_right ih 2)

Conclusion "即使不知道每一步的确切变化，也能证明统一的增长上界。算法复杂度与误差估计经常使用这种逐步累积的预算。"

/-- 给自然数不等式两侧加上相同的右项。 -/
TheoremDoc Nat.add_le_add_right as "Nat.add_le_add_right" in "自然数与整除"
NewTheorem Nat.add_le_add_right
