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
Introduction "测量站用 (x,y)、(u,v) 表示两次平面位移。工程师分别记录它们的点积 xu+yv 与有向面积 xv-yu，想核验两者平方之间的恒等关系。\n\n先把两个平方展开，比较与两个向量长度平方的乘积。"

Statement (x y u v : ℝ) : (x*u+y*v)^2 + (x*v-y*u)^2 = (x^2+y^2)*(u^2+v^2) := by
  Hint "展开左侧的两个平方，注意交叉项符号相反。"
  Hint (hidden := true) "这是多项式恒等式，可以用 `ring`。"
  ring

Conclusion "拉格朗日恒等式把长度乘积拆成点积平方与面积平方。由于后者非负，下一关便能得到一个不等式。"
