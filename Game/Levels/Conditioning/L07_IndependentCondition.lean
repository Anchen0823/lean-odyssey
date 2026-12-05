import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 7
Title "对独立事件进行条件化"
Introduction "证明在正概率条件下，条件概率等于边缘概率恰好刻画事件独立。\n\n相关练习：[混合两个条件分布](../conditioning/6)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : P.given a b hb = P.mass a ↔ P.independent a b := by
  Hint "把条件概率的等式两边乘以正分母。输入 `exact div_eq_iff (ne_of_gt hb)`。"
  Hint (hidden := true) "独立意味着交集概率等于两个边缘概率的乘积。"
  exact div_eq_iff (ne_of_gt hb)

Conclusion "独立性说明给定条件后何时保持原概率。"

/-- 有限分布上，交事件概率等于两个概率乘积的条件。 -/
DefinitionDoc Odyssey.FiniteLaw.independent as "Odyssey.FiniteLaw.independent" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.independent
