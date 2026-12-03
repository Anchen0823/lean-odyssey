import Game.Metadata

World "Invariants"
Level 7
Title "估计线性增长的上界"
Introduction "每步至多增加二，从初值上界推出任意时刻的上界。\n\n相关练习：[从一步增长到全程下界](../invariants/6)。"

Statement (u : Nat → Nat) (c : Nat) (start : u 0 ≤ c) (step : ∀ k, u (k + 1) ≤ u k + 2) (n : Nat) : u n ≤ c + 2 * n := by
  Hint "归纳假设与步长界应在同一个后继分支组合。输入 `induction n`。"
  Hint (hidden := true) "将 ih 两边同时加二，再与 step k 用传递性相接。"
  induction n with
  | zero =>
    Hint (strict := true) "对照左栏与目标。`start` 的类型正好是要交出的结论。输入 `exact start`。"
    exact start
  | succ k ih =>
    Hint (strict := true) "这一步可用 `Nat.le_trans`。将两段自然数的上界连起来。"
    Hint (strict := true) (hidden := true) "输入 `exact Nat.le_trans (step {k}) (Nat.add_le_add_right {ih} 2)`。"
    exact Nat.le_trans (step k) (Nat.add_le_add_right ih 2)

Conclusion "即使每步增量不恒定，相同的预算也能给出统一上界。"

/-- 给自然数不等式两侧加上相同的右项。 -/
TheoremDoc Nat.add_le_add_right as "Nat.add_le_add_right" in "自然数与整除"
NewTheorem Nat.add_le_add_right
