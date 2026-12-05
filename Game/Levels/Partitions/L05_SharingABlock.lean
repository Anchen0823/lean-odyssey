import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 5
Title "在同一块中重建关系"
Introduction "分类系统曾经只保存关系 r，现在改为保存所有等价类。档案员担心这样是否会丢失判断两件物品是否等价的能力。\n\n题面比较两种描述：直接证明 r x y，或者找到一个类 s，其中同时包含 x 和 y。"

Statement {α : Type*} (r : Setoid α) (x y : α) : r x y ↔ ∃ s ∈ r.classes, x ∈ s ∧ y ∈ s := by
  Hint "正向可以考虑以 y 为代表元的类；反向则根据公共类中的成员关系连接两个点。"
  Hint (hidden := true) "直接使用 `exact r.rel_iff_exists_classes`，它刻画了这两种描述的等价。"
  exact r.rel_iff_exists_classes

Conclusion "两个点等价，恰好意味着它们属于同一个块。因此保存完整的划分也能恢复原来的二元等价关系。"

/-- 两个点等价恰好等于它们落入同一块。 -/
TheoremDoc Setoid.rel_iff_exists_classes as "Setoid.rel_iff_exists_classes" in "集合与划分"
NewTheorem Setoid.rel_iff_exists_classes
