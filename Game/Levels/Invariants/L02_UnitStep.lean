import Game.Metadata

World "Invariants"
Level 2
Title "一步一次的累积"
Introduction "另一台计数器每天恰好增加 1。记录员只知道初始读数与每天的更新规则，想预测任意一天的读数。\n\n目标是 `u n = u 0 + n`。归纳假设已经计算出第 k 天的读数，再对等式两边同时加一，就能得到下一天。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 1) = u k + 1) (n : Nat) : u n = u 0 + n := by
  Hint "后继分支先使用 `step k`，得到 u k + 1。归纳假设右边也要增加 1。"
  Hint (hidden := true) "`congrArg Nat.succ ih` 是增加一后的等式，使用 `Eq.trans` 将它接在 `step k` 后面。"
  induction n with
  | zero => rfl
  | succ k ih => exact Eq.trans (step k) (congrArg Nat.succ ih)

Conclusion "固定的每步增量累积成步数。`congrArg` 能将同一个函数作用在等式两边，这里用后继函数将归纳假设整体增加一。"
