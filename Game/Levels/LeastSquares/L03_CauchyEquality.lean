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
Introduction "从面积项判定平面柯西不等式的等号，并处理零坐标。\n\n相关练习：[平面上的柯西不等式](../leastsquares/2)。"

Statement (x y u v : ℝ) : (x*u+y*v)^2 = (x^2+y^2)*(u^2+v^2) ↔ x*v=y*u := by
  Hint "等号等价于面积平方为零。输入 `constructor`。"
  Hint (hidden := true) "先得到 (x*v-y*u)^2=0，再用 sq_eq_zero_iff.mp。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have zero : (x*v-y*u)^2=0 := by nlinarith`。"
    have zero : (x*v-y*u)^2=0 := by nlinarith
    Hint (strict := true) "这条等价式从左往右使用。.mp 后面的证据要与等价式的左边匹配。输入 `exact sub_eq_zero.mp (sq_eq_zero_iff.mp {zero})`。"
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have z := sub_eq_zero.mpr {h}`。"
    have z := sub_eq_zero.mpr h
    Hint (strict := true) "把含乘法的等式或不等式与已有条件一起整理。方括号中的事实也参与计算。输入 `nlinarith [congrArg (fun t : ℝ => t^2) {z}]`。"
    nlinarith [congrArg (fun t : ℝ => t^2) z]

Conclusion "用行列式描述共线性，可以覆盖零向量的情形。"
