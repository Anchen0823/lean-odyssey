import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 4
Title "常量不与变量共同波动"
Introduction "如果其中一个随机变量的收益恒定，求它与任意收益的协方差。\n\n相关练习：[自己与自己的协方差](../covariance/3)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.cov X (fun _ => c)=0 := by
  Hint "常量相对自身均值的偏差为零。输入 `simp [FiniteLaw.cov, FiniteLaw.mean_const]`。"
  Hint (hidden := true) "先用 FiniteLaw.mean_const 化简常量的均值。"
  simp [FiniteLaw.cov, FiniteLaw.mean_const]

Conclusion "一个没有波动的变量与任何变量的协方差为零。"

/-- 常量收益的期望就是它自身。 -/
TheoremDoc Odyssey.FiniteLaw.mean_const as "Odyssey.FiniteLaw.mean_const" in "期望与协方差"
NewTheorem Odyssey.FiniteLaw.mean_const
