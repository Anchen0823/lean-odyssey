import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 1
Title "空事件的权重"
Introduction "概率之境的气象站把所有可能的观测结果放进一个有限样本空间 Ω。它使用课程自定义的 `FiniteLaw Ω` 表示概率分布：每个样本点有非负权重，所有权重之和为 1。\n\n`P.mass s` 是事件 s 中各样本点权重的有限和。第一关先核验没有任何样本点的空事件，其概率是多少。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) : P.mass ∅ = 0 := by
  Hint "展开 `FiniteLaw.mass`，观察求和的指标集合是不是空集。"
  Hint (hidden := true) "用 `simp [FiniteLaw.mass]` 化简空和。"
  simp [FiniteLaw.mass]

Conclusion "空事件的概率为零，因为空和的值为零。反过来，概率为零的事件不一定是空集：某些样本点的权重也可能为零。"

/-- 给有限样本点赋予非负权重，所有权重的和为一。 -/
DefinitionDoc Odyssey.FiniteLaw as "Odyssey.FiniteLaw" in "概率与统计"

/-- 对事件中的样本点求权重之和。 -/
DefinitionDoc Odyssey.FiniteLaw.mass as "Odyssey.FiniteLaw.mass" in "概率与统计"

/-- 空有限集上的和为零。 -/
TheoremDoc Finset.sum_empty as "Finset.sum_empty" in "有限概率与耦合"
NewDefinition Odyssey.FiniteLaw Odyssey.FiniteLaw.mass
NewTheorem Finset.sum_empty

/-- 将指定定义替换为其定义体，以便逐项计算。 -/
TacticDoc unfold
NewTactic unfold
