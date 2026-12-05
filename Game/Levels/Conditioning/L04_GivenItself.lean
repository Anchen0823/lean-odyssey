import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 4
Title "已知自身发生"
Introduction "气象站已经确认事件 b 发生。若只在这些结果中重新统计，b 自身的概率应该是多少？\n\n条件事件概率严格为正。由于 b 与自身的交集仍是 b，条件概率的分子和分母相同。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (b : Finset Ω) (hb : 0 < P.mass b) : P.given b b hb = 1 := by
  Hint "将 b∩b 化简为 b，再检查相同的非零分子与分母。"
  Hint (hidden := true) "用 `simp [FiniteLaw.given, ne_of_gt hb]`。"
  simp [FiniteLaw.given, ne_of_gt hb]

Conclusion "在已知 b 发生的条件下，b 的概率为 1。这一结论来自对条件事件内部权重的重新归一化。"

/-- 分母非零时，可把除法等式变为乘法等式。 -/
TheoremDoc div_eq_iff as "div_eq_iff" in "有限概率与耦合"
NewTheorem div_eq_iff
