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
Introduction "已知三个观测值的平均值。精确计算改用另一个位置以后增加的平方损失。\n\n相关练习：[给两个排序列配对](../leastsquares/4)。"

Statement (x y z μ t : ℝ) (h : x+y+z=3*μ) : (x-t)^2+(y-t)^2+(z-t)^2 = (x-μ)^2+(y-μ)^2+(z-μ)^2+3*(t-μ)^2 := by
  Hint "用总和条件消去一个观测值。输入 `have hz : z = 3*μ-x-y := by linarith`。"
  Hint (hidden := true) "先由 linarith 表达 z，再归一化多项式。"
  have hz : z = 3*μ-x-y := by linarith
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{hz}]`。"
  rw [hz]
  Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
  ring

Conclusion "三倍的中心位移平方正是新增损失。"
