import Game.Levels.Covariance.L05_ProductMoment
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Covariance"
Level 6
Title "把一笔收益拆成两部分"
Introduction "证明协方差可以按第一个变量的加法分配。\n\n相关练习：[把协方差写成乘积矩](../covariance/5)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y Z : Ω → ℝ) : P.cov (fun i => X i+Y i) Z = P.cov X Z+P.cov Y Z := by
  Hint "先使用乘积矩公式。输入 `simp only [OdysseyMoments.product, FiniteLaw.mean_add]`。"
  Hint (hidden := true) "展开逐点乘积后，可用 FiniteLaw.mean_add。"
  simp only [OdysseyMoments.product, FiniteLaw.mean_add]
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。"
  Hint (strict := true) (hidden := true) "输入 `have products : (fun i => (X i+Y i)*Z i) = (fun i => X i*Z i + Y i*Z i) := by funext i; ring`。"
  have products : (fun i => (X i+Y i)*Z i) = (fun i => X i*Z i + Y i*Z i) := by funext i; ring
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{products},FiniteLaw.mean_add]`。"
  rw [products,FiniteLaw.mean_add]
  Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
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
