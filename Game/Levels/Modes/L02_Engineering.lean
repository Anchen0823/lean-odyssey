import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

World "Modes"
Level 2
Title "工程练习 · 给自动化一个引理"
Introduction "同一份维修记录现在交给另一位工程师。他允许使用自动策略，但要求你自己指出支撑结论的数学事实。\n\n尝试用 `nlinarith` 缩短上一关的步骤。它擅长整理多项式关系，却不会代替你判断这里该引入哪个非负事实。"

Statement (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  Hint "比较不等式两边的差。能从哪个平方的非负性得到需要的关系？"
  Hint (hidden := true) "试用 `nlinarith [sq_nonneg (b - a)]`，与手动路线对照。"
  nlinarith [sq_nonneg (b - a)]

Conclusion "短证明省去了显式展开和移项，却没有省去发现关键数学事实的过程。选择有价值的辅助引理，本身就是自动化证明的重要技能。"
