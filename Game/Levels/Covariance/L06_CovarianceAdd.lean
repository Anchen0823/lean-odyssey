import Game.Levels.Covariance.L05_ProductMoment
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 6
Title "把一笔收益拆成两部分"
Introduction "证明协方差可以按第一个变量的加法分配。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y Z : Ω → ℝ) : P.cov (fun i => X i+Y i) Z = P.cov X Z+P.cov Y Z := by
  Hint "先使用乘积矩公式。"
  Hint (hidden := true) "展开逐点乘积后，可用 FiniteLaw.mean_add。"
  simp only [OdysseyMoments.product, FiniteLaw.mean_add]
  have products : (fun i => (X i+Y i)*Z i) = (fun i => X i*Z i + Y i*Z i) := by funext i; ring
  rw [products,FiniteLaw.mean_add]
  ring

Conclusion "这个分配规则也能扩展到有限个变量的和。"

/-- 协方差可沿第一个变量的加法分配。 -/
theorem OdysseyMoments.add {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y Z : Ω → ℝ) : P.cov (fun i => X i+Y i) Z = P.cov X Z+P.cov Y Z :=
  MyGame.Covariance.level6 P X Y Z

/-- 协方差可沿第一个变量的加法分配。 -/
TheoremDoc OdysseyMoments.add as "OdysseyMoments.add" in "期望与协方差"

/-- 两个收益的期望可沿加法拆开。 -/
TheoremDoc Odyssey.FiniteLaw.mean_add as "Odyssey.FiniteLaw.mean_add" in "期望与协方差"
NewTheorem OdysseyMoments.add Odyssey.FiniteLaw.mean_add
