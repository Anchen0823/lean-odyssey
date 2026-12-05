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
Introduction "气象站只有两种可能的读数 u、v，概率分别为 p、1-p。工程师要用一个常数 t 预测下一次读数，并分析平均平方误差。\n\n本关的等式把损失分成两部分：由两种观测差异产生的固有波动，以及预测值偏离加权均值产生的额外损失。先将有限期望展开成两项。"

Statement (p u v t : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).mean (fun i => ((if i=0 then u else v)-t)^2) = p*(1-p)*(u-v)^2+(p*u+(1-p)*v-t)^2 := by
  Hint "展开 `FiniteLaw.mean` 与 `FiniteLaw.twoPoint`，在 0、1 两个样本处计算预测误差。"
  Hint (hidden := true) "用 `simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]`，再用 `ring` 验证多项式恒等式。"
  simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
  ring

Conclusion "对两点分布，平方损失可以明确分解为方差与预测偏差的平方。即使不知道下一次会出现哪个结果，也能比较不同常数预测的好坏。"
