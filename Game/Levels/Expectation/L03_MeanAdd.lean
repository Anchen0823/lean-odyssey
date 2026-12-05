import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 3
Title "两个收益的期望"
Introduction "把同一结果上的两笔收益相加，观察总期望如何变化。\n\n相关练习：[指示函数的期望](../expectation/2)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.mean (fun x => X x + Y x) = P.mean X + P.mean Y := by
  Hint "先分配每一项的权重，再拆有限和。输入 `simp [FiniteLaw.mean, mul_add, Finset.sum_add_distrib]`。"
  Hint (hidden := true) "使用 mul_add 与 Finset.sum_add_distrib。"
  simp [FiniteLaw.mean, mul_add, Finset.sum_add_distrib]

Conclusion "这一线性恒等式无需两个收益独立。"

/-- 把权重乘法分配到两个加数。 -/
TheoremDoc mul_add as "mul_add" in "期望与协方差"
NewTheorem mul_add
