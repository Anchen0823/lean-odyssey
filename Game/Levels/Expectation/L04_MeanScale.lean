import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 4
Title "用统一倍率计价"
Introduction "调度员将所有收益统一乘上一个实数倍率 c，希望确认平均收益如何改变。\n\n这里 c 可以为正、为零，也可以为负。期望的线性性来自乘法和求和的代数规律，不需要 c 非负。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.mean (fun x => c*X x) = c*P.mean X := by
  Hint "先用 `simp only [FiniteLaw.mean, Finset.mul_sum]` 将两边变成同一集合上的求和。"
  Hint (hidden := true) "用 `apply Finset.sum_congr rfl` 将和式相等化为逐项相等，引入下标与成员条件后使用 `ring`。"
  simp only [FiniteLaw.mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

Conclusion "统一缩放随机变量会按同样的倍率缩放期望。证明等式时可以先展开常数乘有限和，再逐个比较对应求和项。"

/-- 把左侧的同一因子移入有限和。 -/
TheoremDoc Finset.mul_sum as "Finset.mul_sum" in "期望与协方差"

/-- 在相同的下标集上用逐项相等证明求和相等。 -/
TheoremDoc Finset.sum_congr as "Finset.sum_congr" in "期望与协方差"
NewTheorem Finset.mul_sum Finset.sum_congr
