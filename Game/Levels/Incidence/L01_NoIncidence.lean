import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 1
Title "没有关联时的度数"
Introduction "把右侧与指定对象有关联的对象数记作度数，先检查空关系。"

Statement {α β : Type*} [Fintype β] (a : α) : degree (fun (_ : α) (_ : β) => False) a = 0 := by
  Hint "过滤一个永不成立的条件会留下空集。"
  Hint (hidden := true) "展开 degree 后化简。"
  simp [degree]

Conclusion "度数由不同的邻居数决定。"

/-- 一个顶点所关联的另一侧顶点数。 -/
DefinitionDoc Odyssey.degree as "Odyssey.degree" in "有限集合与计数"
NewDefinition Odyssey.degree
