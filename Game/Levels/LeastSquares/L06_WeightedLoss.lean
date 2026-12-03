import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 6
Title "两点模型的平方损失"
Introduction "在偏币模型上比较任意预测与平均收益作为预测时的损失。\n\n相关练习：[三次观测的平方损失](../leastsquares/5)。"

Statement (p u v t : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).mean (fun i => ((if i=0 then u else v)-t)^2) = p*(1-p)*(u-v)^2+(p*u+(1-p)*v-t)^2 := by
  Hint "先在两个结果上分别求值，最后整理平方项。输入 `simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]`。"
  Hint (hidden := true) "枚举 Fin 2 用 Fin.sum_univ_two。"
  simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
  Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
  ring

Conclusion "两点之间的收益差与预测值偏离均值的代价在公式中分开出现。"
