import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "Expectation"
Level 2
Title "指示函数的期望"
Introduction "把属于事件时为一、其余为零的随机变量与事件概率联系起来。\n\n相关练习：[常量的期望](../expectation/1)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s : Finset Ω) : P.mean (fun x => if x ∈ s then 1 else 0) = P.mass s := by
  Hint "只保留属于 s 的样本点。输入 `simp [FiniteLaw.mean, FiniteLaw.mass, mul_ite, Finset.sum_ite_mem]`。"
  Hint (hidden := true) "mul_ite 分配乘法，Finset.sum_ite_mem 限制下标。"
  simp [FiniteLaw.mean, FiniteLaw.mass, mul_ite, Finset.sum_ite_mem]

Conclusion "若奖励只取零和一，平均奖励就是获奖概率。"

/-- 把左乘分配到两种条件分支。 -/
TheoremDoc mul_ite as "mul_ite" in "期望与协方差"

/-- 按成员条件置零的有限和等于在交集上求和。 -/
TheoremDoc Finset.sum_ite_mem as "Finset.sum_ite_mem" in "期望与协方差"
NewTheorem mul_ite Finset.sum_ite_mem
