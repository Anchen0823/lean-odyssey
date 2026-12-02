import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

World "Modes"
Level 3
Title "独立挑战 · 和的平方"
Introduction "给定两个任意实数，用前面的方法为和的平方建立上界。自行选择证明路线。"

Statement (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

Conclusion "展开两侧后，它们的差仍是 (a-b)²。你把同一证法迁移到了新的题面。"
