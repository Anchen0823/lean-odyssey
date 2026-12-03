import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 5
Title "把协方差写成乘积矩"
Introduction "展开中心化乘法，用归一化与均值关系消去额外项。\n\n相关练习：[常量不与变量共同波动](../covariance/4)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.mean (fun i => X i*Y i) - P.mean X * P.mean Y := by
  Hint "先逐样本展开乘积，再分配求和。"
  Hint (hidden := true) "四项中两项可移出一个均值，常量项乘的是总概率一。 这段等式链使用多行。在代码编辑模式中保留换行和缩进，输入：\n\n```lean\ncalc\n  P.cov X Y = ∑ i, (P.weight i*(X i*Y i) - (P.weight i*X i)*P.mean Y - (P.weight i*Y i)*P.mean X + P.weight i*(P.mean X*P.mean Y)) := by\n    apply Finset.sum_congr rfl\n    intro i _\n    ring\n  _ = _ := by\n    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]\n    change P.mean (fun i => X i*Y i) - P.mean X*P.mean Y - P.mean Y*P.mean X + P.mean X*P.mean Y = _\n    ring\n```"
  calc
    P.cov X Y = ∑ i, (P.weight i*(X i*Y i) - (P.weight i*X i)*P.mean Y - (P.weight i*Y i)*P.mean X + P.weight i*(P.mean X*P.mean Y)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]
      change P.mean (fun i => X i*Y i) - P.mean X*P.mean Y - P.mean Y*P.mean X + P.mean X*P.mean Y = _
      ring

Conclusion "乘积矩公式往往比中心化定义更适合计算。"

/-- 协方差等于乘积的期望减去两个期望的乘积。 -/
theorem OdysseyMoments.product {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.mean (fun i => X i*Y i) - P.mean X * P.mean Y :=
  MyGame.Covariance.level5 P X Y

/-- 协方差等于乘积的期望减去两个期望的乘积。 -/
TheoremDoc OdysseyMoments.product as "OdysseyMoments.product" in "期望与协方差"
NewTheorem OdysseyMoments.product
