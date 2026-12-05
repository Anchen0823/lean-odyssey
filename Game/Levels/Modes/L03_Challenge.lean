import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

World "Modes"
Level 3
Title "独立挑战 · 和的平方"
Introduction "师傅拿来一张新的误差上界证明任务，不再规定你使用哪条路线。现在要为两个任意实数的和的平方建立上界。\n\n这是独立迁移挑战。请先读清目标，再选择自己的证明方法。"

Statement (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

Conclusion "两边的差仍可写成 (a - b)²，所以先前的不等式方法可以迁移到这个新问题。把证明方法迁移到不同题面，比记住上一关的代码更重要。"
