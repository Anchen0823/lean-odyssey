import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 5
Title "三次观测的平方损失"
Introduction "已知三个观测值的平均值。精确计算改用另一个位置以后增加的平方损失。"

Statement (x y z μ t : ℝ) (h : x+y+z=3*μ) : (x-t)^2+(y-t)^2+(z-t)^2 = (x-μ)^2+(y-μ)^2+(z-μ)^2+3*(t-μ)^2 := by
  Hint "用总和条件消去一个观测值。"
  Hint (hidden := true) "先由 linarith 表达 z，再归一化多项式。"
  have hz : z = 3*μ-x-y := by linarith
  rw [hz]
  ring

Conclusion "三倍的中心位移平方正是新增损失。"
