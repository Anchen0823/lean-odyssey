import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 3
Title "读取单点事件"
Introduction "气象站现在只关心某一个指定结果 x 是否出现。档案员将这一事件记为只包含 x 的有限集合。\n\n`P.weight x` 是单个结果的权重，`P.mass` 则接受一个事件集合。将事件限制为单点后，求和应当只留下该点的权重。"

Statement {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (x : Ω) : P.mass {x} = P.weight x := by
  Hint "展开 `FiniteLaw.mass`，观察单点集合上的求和。"
  Hint (hidden := true) "输入 `simp [FiniteLaw.mass]`。"
  simp [FiniteLaw.mass]

Conclusion "有限概率分布可以由所有单点权重确定。多个样本点构成的事件，其概率就是这些权重的和。"

/-- 读取一个样本点的概率权重。 -/
DefinitionDoc Odyssey.FiniteLaw.weight as "Odyssey.FiniteLaw.weight" in "概率与统计"

/-- 单点集上的和化为那个点的值。 -/
TheoremDoc Finset.sum_singleton as "Finset.sum_singleton" in "有限概率与耦合"
NewDefinition Odyssey.FiniteLaw.weight
NewTheorem Finset.sum_singleton
