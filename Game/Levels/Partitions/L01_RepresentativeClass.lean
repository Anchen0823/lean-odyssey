import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 1
Title "以代表元写出一个类"
Introduction "群岛的档案员已用等价关系给物品分类，现在要正式建立各类的清单。\n\n`Setoid α` 将类型 α 上的等价关系及其性质打包；`r.classes` 是所有等价类组成的集合。固定代表元 y，与 y 等价的所有 x 构成一个类。"

Statement {α : Type*} (r : Setoid α) (y : α) : {x | r x y} ∈ r.classes := by
  Hint "目标是某个集合属于类族，不是某个元素属于底集。找出这个集合的代表元。"
  Hint (hidden := true) "`exact r.mem_classes y`。"
  exact r.mem_classes y

Conclusion "代表元只是等价类的一种描述方式。同一个类可以由不同的成员代表，而不会因此产生额外的类。"

/-- 给类型附加具有自反、对称、传递性质的关系。 -/
DefinitionDoc Setoid as "Setoid" in "集合与划分"

/-- 将所有等价类作为块组成的集合。 -/
DefinitionDoc Setoid.classes as "Setoid.classes" in "集合与划分"

/-- 由任意代表元定义的块属于类族。 -/
TheoremDoc Setoid.mem_classes as "Setoid.mem_classes" in "集合与划分"
NewDefinition Setoid Setoid.classes
NewTheorem Setoid.mem_classes
