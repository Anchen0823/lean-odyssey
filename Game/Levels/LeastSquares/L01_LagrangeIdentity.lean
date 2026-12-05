import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 1
Title "点积与面积的平方和"
Introduction "计算两个平面向量的点积与有向面积，用恒等式联结它们的平方。\n\n相关练习：[方差的符号](../expectation/7)。"

Statement (x y u v : ℝ) : (x*u+y*v)^2 + (x*v-y*u)^2 = (x^2+y^2)*(u^2+v^2) := by
  Hint "展开后四次项会成对抵消。输入 `ring`。"
  Hint (hidden := true) "用 ring 检查多项式恒等式。"
  ring

Conclusion "面积项将成为柯西不等式的余量。"
