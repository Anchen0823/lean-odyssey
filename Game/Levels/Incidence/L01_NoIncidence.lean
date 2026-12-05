import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 1
Title "没有关联时的度数"
Introduction "群岛准备统计小组与工位之间的使用关系。课程用 `degree R a` 表示与左侧对象 a 相关联的右侧对象数，即在有限右侧类型中按 R a 过滤后得到的基数。\n\n先考虑没有任何关联的情况：关系对所有输入都为 False。"

Statement {α β : Type*} [Fintype β] (a : α) : degree (fun (_ : α) (_ : β) => False) a = 0 := by
  Hint "展开 `degree`，观察 `Finset.univ.filter` 的谓词。"
  Hint (hidden := true) "用 `simp [degree]`。"
  simp [degree]

Conclusion "过滤条件永不成立时，邻居集合为空，度数为零。度数统计不同的相关对象，而不是记录出现次数。"

/-- 一个顶点所关联的另一侧顶点数。 -/
DefinitionDoc Odyssey.degree as "Odyssey.degree" in "有限集合与计数"
NewDefinition Odyssey.degree
