import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 4
Title "常量不与变量共同波动"
Introduction "调度员的一项收益随天气变化，另一项却永远是固定值 c。他想知道这两项之间是否存在共同波动。\n\n常量的期望等于 c，因此中心化后的常量恒为零。利用这条事实计算两个中心化变量的乘积。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.cov X (fun _ => c)=0 := by
  Hint "先将常量变量的均值化简为 c，再检查协方差定义中的第二个因子。"
  Hint (hidden := true) "`simp [FiniteLaw.cov, FiniteLaw.mean_const]`。"
  simp [FiniteLaw.cov, FiniteLaw.mean_const]

Conclusion "常量没有波动，与任何变量的协方差都是零。注意这并不需要计算另一个变量的方差。"

/-- 常量收益的期望就是它自身。 -/
TheoremDoc Odyssey.FiniteLaw.mean_const as "Odyssey.FiniteLaw.mean_const" in "期望与协方差"
NewTheorem Odyssey.FiniteLaw.mean_const
