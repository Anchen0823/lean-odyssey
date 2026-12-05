import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 4
Title "已知自身发生"
Introduction "给定一个正概率事件，证明它自身的条件概率为一。\n\n相关练习：[由条件概率还原交集](../conditioning/3)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (b : Finset Ω) (hb : 0 < P.mass b) : P.given b b hb = 1 := by
  Hint "事件与自身的交集仍是自身。输入 `simp [FiniteLaw.given, ne_of_gt hb]`。"
  Hint (hidden := true) "化简 FiniteLaw.given，提供非零分母。"
  simp [FiniteLaw.given, ne_of_gt hb]

Conclusion "这个现象来自条件事件内部的重新归一化。"

/-- 分母非零时，可把除法等式变为乘法等式。 -/
TheoremDoc div_eq_iff as "div_eq_iff" in "有限概率与耦合"
NewTheorem div_eq_iff
