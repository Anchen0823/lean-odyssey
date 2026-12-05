import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 3
Title "从平方读出不等式"
Introduction "现在，测量师要判断两倍乘积是否超过平方和。上一关已说明它们相差一个平方。\n\n先用 `have` 保存这个平方非负的事实，再用 `nlinarith` 整理多项式不等式。重点是找到足够的数学依据，而不只是调用自动策略。"

Statement (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  Hint "目标两边之差是什么？回忆上一关的恒等式，先写出这个平方非负的事实。"
  Hint (hidden := true) "用 `have h := sq_nonneg (a - b)` 把中间事实加入上下文。"
  have h := sq_nonneg (a - b)
  Hint "{h} 已提供关键的非负关系。用 `nlinarith [{h}]` 将它交给自动策略。"
  nlinarith [h]

Conclusion "乘积的上界得到证明。`have` 保存中间结论，`nlinarith` 根据这些关系完成代数推理。遇到相似不等式时，试着先计算两边之差。"

NewTactic «have» nlinarith
