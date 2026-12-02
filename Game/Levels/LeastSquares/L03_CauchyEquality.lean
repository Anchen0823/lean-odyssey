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
Introduction "从面积项判定平面柯西不等式的等号，并处理零坐标。"

Statement (x y u v : ℝ) : (x*u+y*v)^2 = (x^2+y^2)*(u^2+v^2) ↔ x*v=y*u := by
  Hint "等号等价于面积平方为零。"
  Hint (hidden := true) "先得到 (x*v-y*u)^2=0，再用 sq_eq_zero_iff.mp。"
  constructor
  · intro h
    have zero : (x*v-y*u)^2=0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
  · intro h
    have z := sub_eq_zero.mpr h
    nlinarith [congrArg (fun t : ℝ => t^2) z]

Conclusion "用行列式描述共线性，可以覆盖零向量的情形。"
