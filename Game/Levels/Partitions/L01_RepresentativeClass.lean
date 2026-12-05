import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 1
Title "以代表元写出一个类"
Introduction "把与 y 等价的所有点组成集合，证明它确实属于类族。\n\n相关练习：[后继运算能否作用在余数类上](../relations/7)。"

Statement {α : Type*} (r : Setoid α) (y : α) : {x | r x y} ∈ r.classes := by
  Hint "类族收录每一个代表元定义的等价类。输入 `exact r.mem_classes y`。"
  Hint (hidden := true) "直接提供代表元 y。"
  exact r.mem_classes y

Conclusion "不同代表元可以描述同一个集合。"

/-- 给类型附加具有自反、对称、传递性质的关系。 -/
DefinitionDoc Setoid as "Setoid" in "集合与划分"

/-- 将所有等价类作为块组成的集合。 -/
DefinitionDoc Setoid.classes as "Setoid.classes" in "集合与划分"

/-- 由任意代表元定义的块属于类族。 -/
TheoremDoc Setoid.mem_classes as "Setoid.mem_classes" in "集合与划分"
NewDefinition Setoid Setoid.classes
NewTheorem Setoid.mem_classes
