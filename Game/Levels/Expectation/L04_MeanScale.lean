import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 4
Title "用统一倍率计价"
Introduction "将同一个倍率从所有样本的收益移到期望外。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.mean (fun x => c*X x) = c*P.mean X := by
  Hint "展开右侧的常数乘和。"
  Hint (hidden := true) "可以逐项使用乘法交换律。"
  simp only [FiniteLaw.mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

Conclusion "更换收益单位会按同一倍率改变期望。"

/-- 把左侧的同一因子移入有限和。 -/
TheoremDoc Finset.mul_sum as "Finset.mul_sum" in "期望与协方差"

/-- 在相同的下标集上用逐项相等证明求和相等。 -/
TheoremDoc Finset.sum_congr as "Finset.sum_congr" in "期望与协方差"
NewTheorem Finset.mul_sum Finset.sum_congr
