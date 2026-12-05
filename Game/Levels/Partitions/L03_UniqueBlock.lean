import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 3
Title "一个点决定唯一的块"
Introduction "档案员发现同一件物品 x 出现在两份类清单 s、t 中。他怀疑两份清单其实表示同一组物品。\n\n等价类划分不仅覆盖全体，还保证每个元素所属的块唯一。库定理 `Setoid.classes_eqv_classes` 为每个点提供这种唯一性。"

Statement {α : Type*} (r : Setoid α) (x : α) {s t : Set α} (hs : s ∈ r.classes) (ht : t ∈ r.classes) (hxs : x ∈ s) (hxt : x ∈ t) : s=t := by
  Hint "查看 `(Setoid.classes_eqv_classes (r := r) x)` 给出的唯一存在性质。"
  Hint (hidden := true) "通过 `.unique` 提交 `⟨hs,hxs⟩` 和 `⟨ht,hxt⟩`，证明两块相等。"
  exact (Setoid.classes_eqv_classes (r := r) x).unique ⟨hs,hxs⟩ ⟨ht,hxt⟩

Conclusion "一个公共点足以识别整个等价类。即使两份清单使用了不同的代表元，它们也不能是两个不同却部分重叠的块。"

/-- 用同一性质的唯一存在证明比较两个见证。 -/
TheoremDoc ExistsUnique.unique as "ExistsUnique.unique" in "集合与划分"

/-- 划分中共享一点的两块相等。 -/
TheoremDoc Setoid.eq_of_mem_eqv_class as "Setoid.eq_of_mem_eqv_class" in "集合与划分"
NewTheorem ExistsUnique.unique Setoid.eq_of_mem_eqv_class
