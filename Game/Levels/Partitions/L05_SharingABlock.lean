import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 5
Title "在同一块中重建关系"
Introduction "把代表元给出的二元关系解释为两个点落入了同一个块。\n\n相关练习：[不同块互不相交](../partitions/4)。"

Statement {α : Type*} (r : Setoid α) (x y : α) : r x y ↔ ∃ s ∈ r.classes, x ∈ s ∧ y ∈ s := by
  Hint "正向可选 y 所在的块，反向可用关系的对称与传递。输入 `exact r.rel_iff_exists_classes`。"
  Hint (hidden := true) "r.rel_iff_exists_classes 给出两种描述之间的对应。"
  exact r.rel_iff_exists_classes

Conclusion "从划分本身可以恢复原来的二元关系。"

/-- 两个点等价恰好等于它们落入同一块。 -/
TheoremDoc Setoid.rel_iff_exists_classes as "Setoid.rel_iff_exists_classes" in "集合与划分"
NewTheorem Setoid.rel_iff_exists_classes
