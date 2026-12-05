import Game.Levels.Covariance.L06_CovarianceAdd
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 7
Title "两个收益相加后的方差"
Introduction "两笔收益 X、Y 在同一次航行中产生。调度员不只关心各自的波动，还要评估总收益的方差。\n\n方差可以改写成变量与自身的协方差。将和与自身的协方差分别对两个位置展开，会出现两个方差项与两个交叉项。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.variance (fun i => X i+Y i) = P.variance X+P.variance Y+2*P.cov X Y := by
  Hint "先用方差与协方差的关系，将总方差转成协方差，再使用 `OdysseyMoments.add`。"
  Hint (hidden := true) "需要分别展开两个变量位置，可用对称性将第二位置的加法换到第一位置；将对角项改回方差后，用 `ring` 合并交叉项。"
  have diag (F : Ω → ℝ) : P.variance F = P.cov F F := by simp [FiniteLaw.variance,FiniteLaw.cov,pow_two]
  have sym (F G : Ω → ℝ) : P.cov F G = P.cov G F := by simp [FiniteLaw.cov,mul_comm]
  rw [diag,OdysseyMoments.add, sym X, sym Y, OdysseyMoments.add, OdysseyMoments.add, ← diag, ← diag, sym Y X]
  ring

Conclusion "总方差等于两个方差之和再加两倍协方差。只有当协方差为零时，才可直接把两个方差相加；期望相加则没有这一限制。"

/-- 一个与样本点无关的右乘因子可移出期望。 -/
TheoremDoc Odyssey.FiniteLaw.mean_mul_const as "Odyssey.FiniteLaw.mean_mul_const" in "期望与协方差"
NewTheorem Odyssey.FiniteLaw.mean_mul_const
