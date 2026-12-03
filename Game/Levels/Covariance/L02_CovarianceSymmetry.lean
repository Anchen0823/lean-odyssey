import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 2
Title "交换两个收益"
Introduction "用可交换的实数乘法验证协方差对两个变量对称。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.cov Y X := by
  Hint "两个中心值的乘积交换次序后保持原值。"
  Hint (hidden := true) "可以先比较送入 mean 的两个函数。"
  unfold FiniteLaw.cov
  congr 1
  funext i
  exact mul_comm _ _

Conclusion "协方差刻画的是对称的共同变化。"

/-- 两个收益相对各自均值的偏差乘积的期望。 -/
DefinitionDoc Odyssey.FiniteLaw.cov as "Odyssey.FiniteLaw.cov" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.cov

/-- 把具有共同外层运算的等式归约为相应参数之间的等式。 -/
TacticDoc congr
NewTactic congr
