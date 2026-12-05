import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 2
Title "交换两个收益"
Introduction "调度员希望量化两笔收益是否倾向于一起增加或一起减少。\n\n本课程的 `P.cov X Y` 是两个中心化变量乘积的期望。交换 X 和 Y 后，每个样本对应的两个实数因子只是调换了乘法顺序。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.cov Y X := by
  Hint "展开 `FiniteLaw.cov`，先比较送入期望的两个函数，而不是直接展开整个有限和。"
  Hint (hidden := true) "用 `congr 1`、`funext i` 将目标化为实数乘法的交换律，再用 `exact mul_comm _ _`。"
  unfold FiniteLaw.cov
  congr 1
  funext i
  exact mul_comm _ _

Conclusion "协方差对两个变量对称，因此比较共同波动时不会因选择哪个变量写在前面而改变数值。"

/-- 两个收益相对各自均值的偏差乘积的期望。 -/
DefinitionDoc Odyssey.FiniteLaw.cov as "Odyssey.FiniteLaw.cov" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.cov

/-- 把具有共同外层运算的等式归约为相应参数之间的等式。 -/
TacticDoc congr
NewTactic congr
