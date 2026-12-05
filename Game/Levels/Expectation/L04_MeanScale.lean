import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 4
Title "用统一倍率计价"
Introduction "将同一个倍率从所有样本的收益移到期望外。\n\n相关练习：[两个收益的期望](../expectation/3)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.mean (fun x => c*X x) = c*P.mean X := by
  Hint "展开右侧的常数乘和。输入 `simp only [FiniteLaw.mean, Finset.mul_sum]`。"
  Hint (hidden := true) "可以逐项使用乘法交换律。"
  simp only [FiniteLaw.mean, Finset.mul_sum]
  Hint (strict := true) "这一步可用 `Finset.sum_congr`。在相同的下标集上用逐项相等证明求和相等。输入 `apply Finset.sum_congr rfl`。"
  apply Finset.sum_congr rfl
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro i _`。"
  intro i _
  Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
  ring

Conclusion "更换收益单位会按同一倍率改变期望。"

/-- 把左侧的同一因子移入有限和。 -/
TheoremDoc Finset.mul_sum as "Finset.mul_sum" in "期望与协方差"

/-- 在相同的下标集上用逐项相等证明求和相等。 -/
TheoremDoc Finset.sum_congr as "Finset.sum_congr" in "期望与协方差"
NewTheorem Finset.mul_sum Finset.sum_congr
