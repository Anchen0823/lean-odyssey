import Game.Metadata
import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Odyssey

World "Conditioning"
Level 7
Title "对独立事件进行条件化"
Introduction "气象站想判断某条额外消息 b 是否会改变事件 a 的概率。如果知道 b 后，a 的概率与原来完全相同，这和独立性的乘积刻画有何关系？\n\n`P.independent a b` 定义为交集概率等于两个边缘概率的乘积。利用 b 的非零概率，将条件概率等式转成乘积等式。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (a b : Finset Ω) (hb : 0 < P.mass b) : P.given a b hb = P.mass a ↔ P.independent a b := by
  Hint "将两侧定义展开后，观察左侧是一条分式等式，右侧是乘法等式。"
  Hint (hidden := true) "`exact div_eq_iff (ne_of_gt hb)`。"
  exact div_eq_iff (ne_of_gt hb)

Conclusion "当 b 具有正概率时，独立性恰好意味着给定 b 不改变 a 的概率。独立并不意味着两个事件不可能同时发生。"

/-- 有限分布上，交事件概率等于两个概率乘积的条件。 -/
DefinitionDoc Odyssey.FiniteLaw.independent as "Odyssey.FiniteLaw.independent" in "概率与统计"
NewDefinition Odyssey.FiniteLaw.independent
