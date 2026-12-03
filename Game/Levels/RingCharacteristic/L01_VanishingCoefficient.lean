import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 1
Title "何时一个自然数系数消失"
Introduction "在特征 p 的环中，若自然数 n 是 p 的倍数，证明它在环中的像为零。\n\n相关练习：[把环同态降到商环](../quotientrings/7)、[比较两份候选分解](../primefactors/7)。"

Statement (R : Type*) [Ring R] (p n : ℕ) [CharP R p] (h : p ∣ n) : (n:R)=0 := by
  Hint "把环中为零的判断翻译回自然数整除。"
  Hint (hidden := true) "也可将倍数显式写成 p*k 再取像。 输入 `exact (CharP.cast_eq_zero_iff R p n).mpr h`。"
  exact (CharP.cast_eq_zero_iff R p n).mpr h

Conclusion "运算中消失的整数系数由特征决定。"

/-- 记录哪些自然数系数在环中等于零。 -/
DefinitionDoc CharP as "CharP" in "群与环"

/-- 自然数系数消失当且仅当它是特征的倍数。 -/
TheoremDoc CharP.cast_eq_zero_iff as "CharP.cast_eq_zero_iff" in "环与商环"
NewDefinition CharP
NewTheorem CharP.cast_eq_zero_iff
