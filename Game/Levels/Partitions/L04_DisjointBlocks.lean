import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 4
Title "不同块互不相交"
Introduction "将两个不同的等价类转化成集合不交的结论。"

Statement {α : Type*} (r : Setoid α) {s t : Set α} (hs : s ∈ r.classes) (ht : t ∈ r.classes) (hne : s ≠ t) : Disjoint s t := by
  Hint "假设存在公共点，那一点将决定两个块相等。"
  Hint (hidden := true) "从 Set.disjoint_left.mpr 开始。"
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne ((Setoid.classes_eqv_classes (r := r) x).unique ⟨hs,hx⟩ ⟨ht,hy⟩)

Conclusion "划分的覆盖与不同块不交这两个性质现在都有证据。"

/-- 用公共点会导出矛盾来刻画集合不交。 -/
TheoremDoc Set.disjoint_left as "Set.disjoint_left" in "集合与划分"
NewTheorem Set.disjoint_left
