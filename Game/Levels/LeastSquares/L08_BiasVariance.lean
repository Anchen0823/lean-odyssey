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
Introduction "从有限加权和证明，任意常数预测的平方损失等于方差加上其相对均值的平方偏差。\n\n预测值是任意常数。检查最后的误差分解是否仍包含它偏离均值的部分。 需要回看相关练习时，可打开[哪一种偏币波动最大](../leastsquares/7)。"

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

Conclusion "中心化后，加权偏差的一阶交叉项总和为零。"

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
