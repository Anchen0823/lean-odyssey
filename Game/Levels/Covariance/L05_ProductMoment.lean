import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 5
Title "把协方差写成乘积矩"
Introduction "档案员需要频繁计算两项收益的协方差，却不想每次都先减去各自均值再逐项相乘。\n\n将两个中心化因子的乘积展开成四项，分别利用期望的线性性和总权重为 1。目标是用乘积的期望减去两个均值的乘积。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.mean (fun i => X i*Y i) - P.mean X * P.mean Y := by
  Hint "先用 `Finset.sum_congr` 逐点证明带权乘积的展开式。"
  Hint (hidden := true) "拆开有限和，用 `← Finset.sum_mul` 提出与下标无关的均值，再用 `P.total` 和 `ring`。"
  calc
    P.cov X Y = ∑ i, (P.weight i*(X i*Y i) - (P.weight i*X i)*P.mean Y - (P.weight i*Y i)*P.mean X + P.weight i*(P.mean X*P.mean Y)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]
      change P.mean (fun i => X i*Y i) - P.mean X*P.mean Y - P.mean Y*P.mean X + P.mean X*P.mean Y = _
      ring

Conclusion "乘积矩公式把协方差转化为 E[XY]−E[X]E[Y]，适合计算与进一步代数推导。它与中心化定义完全等价。"

/-- 协方差等于乘积的期望减去两个期望的乘积。 -/
theorem OdysseyMoments.product {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.mean (fun i => X i*Y i) - P.mean X * P.mean Y :=
  MyGame.Covariance.level5 P X Y

/-- 协方差等于乘积的期望减去两个期望的乘积。 -/
TheoremDoc OdysseyMoments.product as "OdysseyMoments.product" in "期望与协方差"
NewTheorem OdysseyMoments.product
