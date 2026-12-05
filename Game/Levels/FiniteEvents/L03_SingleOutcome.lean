import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 3
Title "读取单点事件"
Introduction "区分单点的权重与多个样本点组成的事件。\n\n相关练习：[全空间的权重](../finiteevents/2)。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (x : Ω) : P.mass {x} = P.weight x := by
  Hint "单点有限和只留下一个值。输入 `simp [FiniteLaw.mass]`。"
  Hint (hidden := true) "尝试 simp [FiniteLaw.mass]。"
  simp [FiniteLaw.mass]

Conclusion "把概率分配给单点就决定了整个有限分布。"

/-- 读取一个样本点的概率权重。 -/
DefinitionDoc Odyssey.FiniteLaw.weight as "Odyssey.FiniteLaw.weight" in "概率与统计"

/-- 单点集上的和化为那个点的值。 -/
TheoremDoc Finset.sum_singleton as "Finset.sum_singleton" in "有限概率与耦合"
NewDefinition Odyssey.FiniteLaw.weight
NewTheorem Finset.sum_singleton
