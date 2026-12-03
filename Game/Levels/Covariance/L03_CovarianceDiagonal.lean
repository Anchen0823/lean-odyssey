import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 3
Title "自己与自己的协方差"
Introduction "比较方差与一个变量和自身之间的协方差。\n\n相关练习：[交换两个收益](../covariance/2)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : P.cov X X = P.variance X := by
  Hint "此时两个中心化因子完全相同。输入 `simp [FiniteLaw.cov, FiniteLaw.variance, pow_two]`。"
  Hint (hidden := true) "将平方改写为两个相同因子的积。"
  simp [FiniteLaw.cov, FiniteLaw.variance, pow_two]

Conclusion "方差是协方差在对角线上的值。"
