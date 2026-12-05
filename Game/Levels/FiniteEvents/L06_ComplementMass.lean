import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 6
Title "失效与成功的概率"
Introduction "调度员已掌握成功事件 s 的概率，希望直接计算失败的概率。`sᶜ` 是相对于整个有限样本空间的补集。\n\n事件及其补集不相交，合起来覆盖所有可能结果。先将补集和原事件的权重相加，再用总权重为 1 的归一化条件。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s : Finset Ω) : P.mass sᶜ = 1 - P.mass s := by
  Hint "用 `Finset.sum_compl_add_sum s P.weight` 取得补集与原事件的求和等式，再使用 `P.total`。"
  Hint (hidden := true) "等式形如 A+B=1；`eq_sub_of_add_eq` 将它改写为 A=1-B。"
  have h := Finset.sum_compl_add_sum s P.weight
  rw [P.total] at h
  exact eq_sub_of_add_eq h

Conclusion "补事件概率等于 1 减去原事件概率。证明利用的是两部分恰好覆盖全体，而不是额外假设成功与失败独立。"

/-- 补集与原事件的和等于全体上的和。 -/
TheoremDoc Finset.sum_compl_add_sum as "Finset.sum_compl_add_sum" in "有限概率与耦合"

/-- 把加法等式改写成一个差。 -/
TheoremDoc eq_sub_of_add_eq as "eq_sub_of_add_eq" in "有限概率与耦合"
NewTheorem Finset.sum_compl_add_sum eq_sub_of_add_eq
