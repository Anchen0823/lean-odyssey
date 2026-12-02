import Game.Metadata

World "Invariants"
Level 5
Title "每两步回到原值"
Introduction "从两步周期推导偶数下标上的共同值。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 2) = u k) (n : Nat) : u (2 * n) = u 0 := by
  Hint "对乘二之前的 n 归纳，下一次取样正好经过两步。"
  Hint (hidden := true) "对 step 的参数选择 2*k，两次采样的下标之差正好为二。"
  induction n with
  | zero => rfl
  | succ k ih => exact Eq.trans (step (2 * k)) ih

Conclusion "按周期取样，将两步递推转成一次归纳步。"
