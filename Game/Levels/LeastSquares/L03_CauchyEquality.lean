import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 3
Title "何时达到点积上界"
Introduction "不等式提供了最大可能的点积大小，工程师进一步想知道什么时候恰好取到这个上界。\n\n由拉格朗日恒等式，取等意味着面积平方为零；反过来，面积为零也应当让余量消失。分别证明这两个方向。"

Statement (x y u v : ℝ) : (x*u+y*v)^2 = (x^2+y^2)*(u^2+v^2) ↔ x*v=y*u := by
  Hint "正向先证明 `(x*v-y*u)^2 = 0`，然后消去平方。"
  Hint (hidden := true) "用 `sub_eq_zero.mp (sq_eq_zero_iff.mp zero)`；反向从 h 得到差为零，将其平方后交给 `nlinarith`。"
  constructor
  · intro h
    have zero : (x*v-y*u)^2=0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
  · intro h
    have z := sub_eq_zero.mpr h
    nlinarith [congrArg (fun t : ℝ => t^2) z]

Conclusion "平面柯西不等式取等恰好对应 xv=yu。这种用行列式刻画的共线条件也覆盖其中一个向量为零的情况。"
