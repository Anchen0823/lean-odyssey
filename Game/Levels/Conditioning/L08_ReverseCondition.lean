import Game.Levels.Conditioning.L03_MultiplyCondition
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 8
Title "挑战：交换条件方向"
Introduction "两个条件事件的概率均为正，从反向条件概率恢复正向条件概率。\n\n两个条件概率的条件事件不同。核对正概率假设分别允许哪个分母出现。 需要回看相关练习时，可打开[对独立事件进行条件化](../conditioning/7)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (ha : 0 < P.mass a) (hb : 0 < P.mass b) : P.given a b hb = P.given b a ha * P.mass a / P.mass b := by
  rw [OdysseyCondition.product, Finset.inter_comm b a]
  rfl

Conclusion "交换交集里的事件不改变概率，条件分母会随方向改变。"

/-- 交换有限交的两个事件。 -/
TheoremDoc Finset.inter_comm as "Finset.inter_comm" in "有限概率与耦合"
NewTheorem Finset.inter_comm
