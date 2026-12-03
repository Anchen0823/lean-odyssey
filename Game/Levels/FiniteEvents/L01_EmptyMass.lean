import Game.Metadata
import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

World "FiniteEvents"
Level 1
Title "空事件的权重"
Introduction "从事件的有限和定义读出空事件的概率。\n\n`unfold FiniteLaw.mass` 将事件概率的名字展开成它的定义。也可以把定义放在 `simp` 的方括号里，让 Lean 展开后继续化简。\n\n相关练习：[映射什么时候保留个数](../counting/7)。"

Statement {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) : P.mass ∅ = 0 := by
  Hint "展开 mass，检查求和下标。输入 `simp [FiniteLaw.mass]`。"
  Hint (hidden := true) "空和的值为零。"
  simp [FiniteLaw.mass]

Conclusion "它也允许样本空间中的个别结果权重为零。"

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
