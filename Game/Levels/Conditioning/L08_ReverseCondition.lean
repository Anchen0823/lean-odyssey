import Game.Levels.Conditioning.L03_MultiplyCondition
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 8
Title "挑战：交换条件方向"
Introduction "调度员已知给定故障时的报警概率，却想知道给定报警时的故障概率。两个条件方向显然不能随意交换。\n\n这是独立挑战。题面给出两个事件的正概率，请核验从反向条件概率恢复正向条件概率的公式。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (ha : 0 < P.mass a) (hb : 0 < P.mass b) : P.given a b hb = P.given b a ha * P.mass a / P.mass b := by
  rw [OdysseyCondition.product, Finset.inter_comm b a]
  rfl

Conclusion "两个方向共用同一个交事件概率，但分母分别是各自的条件事件概率。贝叶斯公式通过交集将这两种不同的归一化连接起来。"

/-- 交换有限交的两个事件。 -/
TheoremDoc Finset.inter_comm as "Finset.inter_comm" in "有限概率与耦合"
NewTheorem Finset.inter_comm
