import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 6
Title "失效与成功的概率"
Introduction "把事件与它的补集拼回整个空间。\n\n相关练习：[互斥事件相加](../finiteevents/5)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s : Finset Ω) : P.mass sᶜ = 1 - P.mass s := by
  Hint "补集与原事件的两个和相加等于总和。输入 `have h := Finset.sum_compl_add_sum s P.weight`。"
  Hint (hidden := true) "先取得 Finset.sum_compl_add_sum s P.weight。"
  have h := Finset.sum_compl_add_sum s P.weight
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [P.total] at {h}`。"
  rw [P.total] at h
  Hint (strict := true) "这一步可用 `eq_sub_of_add_eq`。把加法等式改写成一个差。输入 `exact eq_sub_of_add_eq {h}`。"
  exact eq_sub_of_add_eq h

Conclusion "计算至少一次成功时常先计算全都失败的概率。"

/-- 补集与原事件的和等于全体上的和。 -/
TheoremDoc Finset.sum_compl_add_sum as "Finset.sum_compl_add_sum" in "有限概率与耦合"

/-- 把加法等式改写成一个差。 -/
TheoremDoc eq_sub_of_add_eq as "eq_sub_of_add_eq" in "有限概率与耦合"
NewTheorem Finset.sum_compl_add_sum eq_sub_of_add_eq
