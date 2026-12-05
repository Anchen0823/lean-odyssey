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
Introduction "工程师记录了三次观测 x、y、z，平均值为 μ。他想比较用任意 t 预测所有观测与用 μ 预测时的平方误差总和。\n\n假设 h 表达了均值关系。借助它消去一个变量，将目标变为多项式恒等式。"

Statement (x y z μ t : ℝ) (h : x+y+z=3*μ) : (x-t)^2+(y-t)^2+(z-t)^2 = (x-μ)^2+(y-μ)^2+(z-μ)^2+3*(t-μ)^2 := by
  Hint "从 x+y+z=3*μ 解出 z，以便在等式两侧消除同一个变量。"
  Hint (hidden := true) "用 `have hz : z = 3*μ-x-y := by linarith`，接着 `rw [hz]` 和 `ring`。"
  have hz : z = 3*μ-x-y := by linarith
  rw [hz]
  ring

Conclusion "偏离均值 t-μ 会额外增加三倍的位移平方。因此在这三个观测上，均值使平方损失最小。"
