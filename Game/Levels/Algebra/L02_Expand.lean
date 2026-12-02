import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 2
Title "平方差了多少"
Introduction "把二次式整理成完全平方。"

Statement (a b : ℝ) : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by
  Hint "ring 可以比较等式两侧的多项式系数。"
  Hint (hidden := true) "无需为 a 或 b 指定数值，等式对所有系数成立。"
  ring

Conclusion "这个恒等式把代数整理与下一关的序关系连接起来。"

NewTactic ring
