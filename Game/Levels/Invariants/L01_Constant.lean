import Game.Metadata

World "Invariants"
Level 1
Title "每一步都保持原值"
Introduction "王国的航程计数器每晚更新一次。工程师保证每次更新都保持读数不变，但需要证明第 n 天的读数也等于第一天的读数。\n\n`step` 只描述相邻两天之间的关系。要把局部关系传递到任意 n，需要对天数做归纳。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 1) = u k) (n : Nat) : u n = u 0 := by
  Hint "对 n 归纳。零分支两边都是 u 0；后继分支先从 u (k + 1) 回到 u k。"
  Hint (hidden := true) "`step k` 连接新旧读数，再用 `Eq.trans` 接上归纳假设 ih。"
  induction n with
  | zero => rfl
  | succ k ih => exact Eq.trans (step k) ih

Conclusion "每一步保持的等式可以沿任意长的序列传递。归纳的价值在于把局部更新规则变成全程都成立的规律。"
