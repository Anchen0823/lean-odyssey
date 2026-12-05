import Game.Levels.Covariance.L06_CovarianceAdd
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 7
Title "两个收益相加后的方差"
Introduction "算出总方差中两个变量共同变化带来的校正项。\n\n相关练习：[把一笔收益拆成两部分](../covariance/6)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.variance (fun i => X i+Y i) = P.variance X+P.variance Y+2*P.cov X Y := by
  Hint "总方差是和与自身的协方差。"
  Hint (hidden := true) "展开两个变量，注意交叉项出现两遍。 输入 `have diag (F : Ω → ℝ) : P.variance F = P.cov F F := by simp [FiniteLaw.variance,FiniteLaw.cov,pow_two]`。"
  have diag (F : Ω → ℝ) : P.variance F = P.cov F F := by simp [FiniteLaw.variance,FiniteLaw.cov,pow_two]
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have sym (F G : Ω → ℝ) : P.cov F G = P.cov G F := by simp [FiniteLaw.cov,mul_comm]`。"
  have sym (F G : Ω → ℝ) : P.cov F G = P.cov G F := by simp [FiniteLaw.cov,mul_comm]
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。"
  Hint (strict := true) (hidden := true) "输入 `rw [{diag},OdysseyMoments.add, {sym} X, {sym} Y, OdysseyMoments.add, OdysseyMoments.add, ← {diag}, ← {diag}, {sym} Y X]`。"
  rw [diag,OdysseyMoments.add, sym X, sym Y, OdysseyMoments.add, OdysseyMoments.add, ← diag, ← diag, sym Y X]
  Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
  ring

Conclusion "总方差只有在协方差为零时等于两个方差之和。"

/-- 一个与样本点无关的右乘因子可移出期望。 -/
TheoremDoc Odyssey.FiniteLaw.mean_mul_const as "Odyssey.FiniteLaw.mean_mul_const" in "期望与协方差"
NewTheorem Odyssey.FiniteLaw.mean_mul_const
