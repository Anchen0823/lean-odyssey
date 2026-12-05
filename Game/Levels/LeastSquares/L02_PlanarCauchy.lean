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
Introduction "工程师希望给两次位移的点积提供一个只依赖向量长度的上界。\n\n回想上一关的恒等式：右侧减去点积平方，剩下的是有向面积的平方。只要证明这项非负，就能得到平面柯西不等式。"

Statement (x y u v : ℝ) : (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  Hint "观察右侧与左侧的差，找出它是哪一个表达式的平方。"
  Hint (hidden := true) "用 `nlinarith [sq_nonneg (x*v-y*u)]`。"
  nlinarith [sq_nonneg (x*v-y*u)]

Conclusion "平方证书说明不等式对零向量也成立，不需要除以任何坐标或向量长度。"
