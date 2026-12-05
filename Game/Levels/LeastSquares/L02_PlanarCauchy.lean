import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 2
Title "平面上的柯西不等式"
Introduction "从一个非负平方中读出两个向量点积的上界。\n\n相关练习：[点积与面积的平方和](../leastsquares/1)。"

Statement (x y u v : ℝ) : (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  Hint "找出上界减去点积平方的因式形式。输入 `nlinarith [sq_nonneg (x*v-y*u)]`。"
  Hint (hidden := true) "向 nlinarith 提供 sq_nonneg (x*v-y*u)。"
  nlinarith [sq_nonneg (x*v-y*u)]

Conclusion "这个界允许零向量，也无需除以任一坐标。"
