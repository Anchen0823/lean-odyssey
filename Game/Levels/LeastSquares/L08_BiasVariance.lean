import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

World "LeastSquares"
Level 8
Title "挑战：一般有限分布的偏差–方差分解"
Introduction "工程师不再局限于两种天气，而要针对任意有限概率分布评估常数预测 c 的平均平方损失。\n\n这是独立综合挑战。题面的右侧是随机变量的方差与其均值偏离 c 的平方之和，请证明两种计算方式一致。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.mean (fun i => (X i-c)^2) = P.variance X + (P.mean X-c)^2 := by
  let μ := P.mean X
  have centered : (∑ i, P.weight i * (X i-μ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]
    change μ-μ = 0
    ring
  calc
    P.mean (fun i => (X i-c)^2) = ∑ i, (P.weight i*(X i-μ)^2 + P.weight i*(X i-μ)*(2*(μ-c)) + P.weight i*(μ-c)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = P.variance X + (P.mean X-c)^2 := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, centered, zero_mul, add_zero, P.total, one_mul]
      rfl

Conclusion "围绕均值展开平方后，所有加权的一阶偏差之和为零，交叉项便消失。这种分解把不可避免的固有波动与可由预测选择控制的偏差区分开来。"

/-- A constant predictor's weighted squared loss splits into variance and squared bias. -/
theorem Odyssey.FiniteLaw.squared_loss {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.mean (fun i => (X i-c)^2) = P.variance X + (P.mean X-c)^2 :=
  MyGame.LeastSquares.level8 P X c

/-- 任意常数预测的均方误差等于方差加平方偏差。 -/
TheoremDoc Odyssey.FiniteLaw.squared_loss as "Odyssey.FiniteLaw.squared_loss" in "期望与协方差"

/-- 对同一下标集的逐项差求和，得到两个和的差。 -/
TheoremDoc Finset.sum_sub_distrib as "Finset.sum_sub_distrib" in "期望与协方差"

/-- 零作为左边因子时乘积为零。 -/
TheoremDoc MulZeroClass.zero_mul as "MulZeroClass.zero_mul" in "期望与协方差"
NewTheorem Odyssey.FiniteLaw.squared_loss Finset.sum_sub_distrib MulZeroClass.zero_mul
