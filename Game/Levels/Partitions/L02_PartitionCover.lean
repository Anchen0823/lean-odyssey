import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 2
Title "找到包含给定点的块"
Introduction "从一个点出发，构造划分中包含它的块。\n\n相关练习：[以代表元写出一个类](../partitions/1)。"

Statement {α : Type*} (r : Setoid α) (x : α) : ∃ s ∈ r.classes, x ∈ s := by
  Hint "用点 x 本身作代表元。输入 `exact ⟨_,r.mem_classes x,r.refl' x⟩`。"
  Hint (hidden := true) "证明属于自身类时用自反性。"
  exact ⟨_,r.mem_classes x,r.refl' x⟩

Conclusion "类族覆盖整个底集。"

/-- 每个点恰好属于一个等价类。 -/
TheoremDoc Setoid.classes_eqv_classes as "Setoid.classes_eqv_classes" in "集合与划分"
NewTheorem Setoid.classes_eqv_classes
