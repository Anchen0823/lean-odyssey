import Game.Levels.Covariance.L06_CovarianceAdd
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 7
Title "两个收益相加后的方差"
Introduction "算出总方差中两个变量共同变化带来的校正项。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.variance (fun i => X i+Y i) = P.variance X+P.variance Y+2*P.cov X Y := by
  Hint "总方差是和与自身的协方差。"
  Hint (hidden := true) "展开两个变量，注意交叉项出现两遍。"
  have diag (F : Ω → ℝ) : P.variance F = P.cov F F := by simp [FiniteLaw.variance,FiniteLaw.cov,pow_two]
  have sym (F G : Ω → ℝ) : P.cov F G = P.cov G F := by simp [FiniteLaw.cov,mul_comm]
  rw [diag,OdysseyMoments.add, sym X, sym Y, OdysseyMoments.add, OdysseyMoments.add, ← diag, ← diag, sym Y X]
  ring

Conclusion "总方差只有在协方差为零时等于两个方差之和。"

/-- 一个与样本点无关的右乘因子可移出期望。 -/
TheoremDoc Odyssey.FiniteLaw.mean_mul_const as "Odyssey.FiniteLaw.mean_mul_const" in "期望与协方差"
NewTheorem Odyssey.FiniteLaw.mean_mul_const
