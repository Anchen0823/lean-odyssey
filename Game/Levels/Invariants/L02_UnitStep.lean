import Game.Metadata

World "Invariants"
Level 2
Title "一步一次的累积"
Introduction "每步增加一，推导经过 n 步后与初项的差。\n\n相关练习：[每一步都保持原值](../invariants/1)。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 1) = u k + 1) (n : Nat) : u n = u 0 + n := by
  Hint "后继步骤中，用 step 后还需将归纳假设同时加一。输入 `induction n`。"
  Hint (hidden := true) "congrArg Nat.succ ih 会把两边都增加一。"
  induction n with
  | zero =>
    Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
    rfl
  | succ k ih =>
    Hint (strict := true) "这一步可用 `Eq.trans`。将 x = y 与 y = z 串成 x = z。"
    Hint (strict := true) (hidden := true) "输入 `exact Eq.trans (step {k}) (congrArg Nat.succ {ih})`。"
    exact Eq.trans (step k) (congrArg Nat.succ ih)

Conclusion "归纳把固定的每步增量累积成步数。"
