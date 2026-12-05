import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 3
Title "一个点决定唯一的块"
Introduction "若两个块共享一个点，用唯一性证明它们相等。\n\n相关练习：[找到包含给定点的块](../partitions/2)。"

Statement {α : Type*} (r : Setoid α) (x : α) {s t : Set α} (hs : s ∈ r.classes) (ht : t ∈ r.classes) (hxs : x ∈ s) (hxt : x ∈ t) : s=t := by
  Hint "一个点有且只有一个所属的块。"
  Hint (hidden := true) "使用 ExistsUnique.unique 同时提供两个块的证明。 输入 `exact (Setoid.classes_eqv_classes (r := r) x).unique ⟨hs,hxs⟩ ⟨ht,hxt⟩`。"
  exact (Setoid.classes_eqv_classes (r := r) x).unique ⟨hs,hxs⟩ ⟨ht,hxt⟩

Conclusion "重复命名同一个块不会制造新的块。"

/-- 用同一性质的唯一存在证明比较两个见证。 -/
TheoremDoc ExistsUnique.unique as "ExistsUnique.unique" in "集合与划分"

/-- 划分中共享一点的两块相等。 -/
TheoremDoc Setoid.eq_of_mem_eqv_class as "Setoid.eq_of_mem_eqv_class" in "集合与划分"
NewTheorem ExistsUnique.unique Setoid.eq_of_mem_eqv_class
