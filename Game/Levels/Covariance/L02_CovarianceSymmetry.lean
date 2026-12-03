import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 2
Title "交换两个收益"
Introduction "用可交换的实数乘法验证协方差对两个变量对称。\n\n若目标两侧有相同的外层函数，`congr 1` 尝试去掉一层相同的函数，只留下对应参数需要相等的目标。\n\n相关练习：[中心化后的平均值](../covariance/1)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.cov Y X := by
  Hint "两个中心值的乘积交换次序后保持原值。输入 `unfold FiniteLaw.cov`。"
  Hint (hidden := true) "可以先比较送入 mean 的两个函数。"
  unfold FiniteLaw.cov
  Hint (strict := true) "比较外层相同的表达式，把问题缩小到还不相同的参数。"
  Hint (strict := true) (hidden := true) "输入 `congr 1`。"
  congr 1
  Hint (strict := true) "函数相等可以逐点检验。引入一个任意输入后，看两个函数在这里的输出。输入 `funext i`。"
  funext i
  Hint (strict := true) "这一步可用 `mul_comm`。交换实数乘积中的因子。输入 `exact mul_comm _ _`。"
  exact mul_comm _ _

Conclusion "协方差刻画的是对称的共同变化。"

/-- 两个收益相对各自均值的偏差乘积的期望。 -/
DefinitionDoc Odyssey.FiniteLaw.cov as "Odyssey.FiniteLaw.cov" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.cov

/-- 把具有共同外层运算的等式归约为相应参数之间的等式。 -/
TacticDoc congr
NewTactic congr
