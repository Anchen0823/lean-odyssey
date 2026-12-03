import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 1
Title "中心化后的平均值"
Introduction "减去均值后，证明新的平均值正好为零。\n\n相关练习：[方差的符号](../expectation/7)、[哪一种偏币波动最大](../leastsquares/7)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : P.mean (fun i => X i-P.mean X)=0 := by
  Hint "每个偏差用原权重加权。"
  Hint (hidden := true) "乘法分配后，把共同的均值移出第二个和。 输入 `simp only [FiniteLaw.mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul, sub_self]`。"
  simp only [FiniteLaw.mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul, sub_self]

Conclusion "均值使所有加权偏差正好抵消。"
