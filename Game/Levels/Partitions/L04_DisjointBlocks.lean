import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 4
Title "不同块互不相交"
Introduction "档案员现在确认两份类清单 s、t 确实不同，希望证明它们之间不存在任何公共物品。\n\n将 `Disjoint s t` 展开为对任意公共候选点都能推出 False 的要求。再利用上一关的唯一归属性质。"

Statement {α : Type*} (r : Setoid α) {s t : Set α} (hs : s ∈ r.classes) (ht : t ∈ r.classes) (hne : s ≠ t) : Disjoint s t := by
  Hint "用 `apply Set.disjoint_left.mpr`，再引入假想的公共点 x 及两份成员证据。"
  Hint (hidden := true) "通过 `(Setoid.classes_eqv_classes (r := r) x).unique` 证明 s=t，将等式交给 hne。"
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne ((Setoid.classes_eqv_classes (r := r) x).unique ⟨hs,hx⟩ ⟨ht,hy⟩)

Conclusion "不同等价类互不相交。结合覆盖性，就得到真正的划分：每个元素恰好落在一个块中。"

/-- 用公共点会导出矛盾来刻画集合不交。 -/
TheoremDoc Set.disjoint_left as "Set.disjoint_left" in "集合与划分"
NewTheorem Set.disjoint_left
