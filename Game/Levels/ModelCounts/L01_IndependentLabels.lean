import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 1
Title "分步选择两个标签"
Introduction "组合迷宫的入口开始使用两段式通行证，第一段有 m 种编号，第二段有 n 种编号。档案员想知道完整通行证有多少种。\n\n`Fin m × Fin n` 是由两个有限编号组成的有序对类型，`Fintype.card` 计算整个有限类型的元素个数。每个第一编号都可以与任意第二编号配对。"

Statement (m n : ℕ) : Fintype.card (Fin m × Fin n) = m*n := by
  Hint "先把目标看作两个有限类型的基数相乘。"
  Hint (hidden := true) "`simp` 可以利用 `Fintype.card_prod` 与 `Fin` 的基数公式。"
  simp

Conclusion "乘积类型的基数遵循乘法原理。即使其中一个编号表为空，公式仍然成立，此时不存在完整的通行证。"

/-- 有序对的总数是两坐标选择数的乘积。 -/
TheoremDoc Fintype.card_prod as "Fintype.card_prod" in "有限集合"
NewTheorem Fintype.card_prod

/-- 有限类型中所有元素的数目。 -/
DefinitionDoc Fintype.card as "Fintype.card" in "有限集合与计数"
NewDefinition Fintype.card
