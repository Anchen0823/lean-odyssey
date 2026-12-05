import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 3
Title "两个收益的期望"
Introduction "同一次航行分别带来货运收益 X 与补给收益 Y，调度员希望计算总收益的期望。\n\n先将每个样本对应的权重分配到 X、Y 两项，再把有限和拆开。这里两个收益可以依赖同一个天气结果，不需要假设它们独立。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.mean (fun x => X x + Y x) = P.mean X + P.mean Y := by
  Hint "展开 `FiniteLaw.mean`，用 `mul_add` 将每项权重乘和拆开。"
  Hint (hidden := true) "再用 `Finset.sum_add_distrib`；可尝试 `simp [FiniteLaw.mean, mul_add, Finset.sum_add_distrib]`。"
  simp [FiniteLaw.mean, mul_add, Finset.sum_add_distrib]

Conclusion "期望对加法具有线性性，无论两个随机变量之间有什么依赖关系都成立。这和之后方差加法需要考虑共同波动的情形不同。"

/-- 把权重乘法分配到两个加数。 -/
TheoremDoc mul_add as "mul_add" in "期望与协方差"
NewTheorem mul_add
