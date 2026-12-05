import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 1
Title "中心化后的平均值"
Introduction "调度员开始分析两种收益如何共同波动。先对任意随机变量 X 做中心化：从每个结果的收益中减去其期望。\n\n中心化并不是要求每个偏差都等于零，而是要求所有偏差的加权平均为零。展开期望，利用总权重为 1。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : P.mean (fun i => X i-P.mean X)=0 := by
  Hint "将权重乘以差的式子展开为两项，并拆成两个有限和。"
  Hint (hidden := true) "使用 `FiniteLaw.mean`、`mul_sub`、`Finset.sum_sub_distrib` 与 `← Finset.sum_mul`，最后用 `P.total` 化简。"
  simp only [FiniteLaw.mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul, sub_self]

Conclusion "中心化保留变量相对于均值的波动，同时将新的均值移到零。这个性质也是偏差–方差分解与协方差计算的基础。"
