import Game.Metadata

World "Invariants"
Level 1
Title "每一步都保持原值"
Introduction "从相邻两项相等，证明任意一项等于初项。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 1) = u k) (n : Nat) : u n = u 0 := by
  Hint "在后继分支，先退回到第 k 项。"
  Hint (hidden := true) "step k 的右侧是 u k，接上归纳假设 ih。"
  induction n with
  | zero => rfl
  | succ k ih => exact Eq.trans (step k) ih

Conclusion "把局部保持的关系沿自然数索引传到所有项。"
