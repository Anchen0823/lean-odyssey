import Game.Levels.Covariance.L05_ProductMoment
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 6
Title "把一笔收益拆成两部分"
Introduction "调度员将一笔总收益拆成 X 与 Y 两部分，希望比较总收益与另一项收益 Z 的共同波动。\n\n先使用上一关的乘积矩公式，再利用 `(X i+Y i)*Z i` 的分配律与期望加法性质。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y Z : Ω → ℝ) : P.cov (fun i => X i+Y i) Z = P.cov X Z+P.cov Y Z := by
  Hint "用 `simp only [OdysseyMoments.product, FiniteLaw.mean_add]` 展开乘积矩。"
  Hint (hidden := true) "用 `funext i; ring` 建立逐点乘积函数的等式，改写并应用 `FiniteLaw.mean_add`，最后 `ring`。"
  simp only [OdysseyMoments.product, FiniteLaw.mean_add]
  have products : (fun i => (X i+Y i)*Z i) = (fun i => X i*Z i + Y i*Z i) := by funext i; ring
  rw [products,FiniteLaw.mean_add]
  ring

Conclusion "协方差对每个变量的加法都可分配。第一变量的分配律加上对称性，就能得到第二变量的分配律。"

/-- 协方差可沿第一个变量的加法分配。 -/
theorem OdysseyMoments.add {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y Z : Ω → ℝ) : P.cov (fun i => X i+Y i) Z = P.cov X Z+P.cov Y Z :=
  MyGame.Covariance.level6 P X Y Z

/-- 协方差可沿第一个变量的加法分配。 -/
TheoremDoc OdysseyMoments.add as "OdysseyMoments.add" in "期望与协方差"

/-- 两个收益的期望可沿加法拆开。 -/
TheoremDoc Odyssey.FiniteLaw.mean_add as "Odyssey.FiniteLaw.mean_add" in "期望与协方差"
NewTheorem OdysseyMoments.add Odyssey.FiniteLaw.mean_add
