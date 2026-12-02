import Game.Metadata

World "Invariants"
Level 2
Title "一步一次的累积"
Introduction "每步增加一，推导经过 n 步后与初项的差。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 1) = u k + 1) (n : Nat) : u n = u 0 + n := by
  Hint "后继步骤中，用 step 后还需将归纳假设同时加一。"
  Hint (hidden := true) "congrArg Nat.succ ih 会把两边都增加一。"
  induction n with
  | zero => rfl
  | succ k ih => exact Eq.trans (step k) (congrArg Nat.succ ih)

Conclusion "归纳把固定的每步增量累积成步数。"
