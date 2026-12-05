import Game.Metadata

World "Invariants"
Level 5
Title "每两步回到原值"
Introduction "从两步周期推导偶数下标上的共同值。\n\n相关练习：[两个性质一起归纳](../invariants/4)。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 2) = u k) (n : Nat) : u (2 * n) = u 0 := by
  Hint "对乘二之前的 n 归纳，下一次取样正好经过两步。输入 `induction n`。"
  Hint (hidden := true) "对 step 的参数选择 2*k，两次采样的下标之差正好为二。"
  induction n with
  | zero =>
    Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
    rfl
  | succ k ih =>
    Hint (strict := true) "这一步可用 `Eq.trans`。将 x = y 与 y = z 串成 x = z。"
    Hint (strict := true) (hidden := true) "输入 `exact Eq.trans (step (2 * {k})) {ih}`。"
    exact Eq.trans (step (2 * k)) ih

Conclusion "按周期取样，将两步递推转成一次归纳步。"
