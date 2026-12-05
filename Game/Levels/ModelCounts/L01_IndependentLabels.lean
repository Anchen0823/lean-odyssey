import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 1
Title "分步选择两个标签"
Introduction "每个对象由两个独立标签组成。将完整记录的种数写成两个标签数的乘积。\n\n相关练习：[单射给出与值域的等价](../bijections/7)、[映射什么时候保留个数](../counting/7)。"

Statement (m n : ℕ) : Fintype.card (Fin m × Fin n) = m*n := by
  Hint "每个第一坐标可以跟任意第二坐标配对。输入 `simp`。"
  Hint (hidden := true) "Fintype.card_prod 计算乘积类型。"
  simp

Conclusion "标签数为零时，乘积中没有可选记录。"

/-- 有序对的总数是两坐标选择数的乘积。 -/
TheoremDoc Fintype.card_prod as "Fintype.card_prod" in "有限集合"
NewTheorem Fintype.card_prod

/-- 有限类型中所有元素的数目。 -/
DefinitionDoc Fintype.card as "Fintype.card" in "有限集合与计数"
NewDefinition Fintype.card
