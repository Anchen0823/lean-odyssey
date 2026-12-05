import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 4
Title "不同块互不相交"
Introduction "将两个不同的等价类转化成集合不交的结论。\n\n相关练习：[一个点决定唯一的块](../partitions/3)。"

Statement {α : Type*} (r : Setoid α) {s t : Set α} (hs : s ∈ r.classes) (ht : t ∈ r.classes) (hne : s ≠ t) : Disjoint s t := by
  Hint "假设存在公共点，那一点将决定两个块相等。输入 `apply Set.disjoint_left.mpr`。"
  Hint (hidden := true) "从 Set.disjoint_left.mpr 开始。"
  apply Set.disjoint_left.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x hx hy`。"
  intro x hx hy
  Hint (strict := true) "这一步可用 `Setoid.classes_eqv_classes`。每个点恰好属于一个等价类。"
  Hint (strict := true) (hidden := true) "输入 `exact hne ((Setoid.classes_eqv_classes (r := r) {x}).unique ⟨hs,{hx}⟩ ⟨ht,{hy}⟩)`。"
  exact hne ((Setoid.classes_eqv_classes (r := r) x).unique ⟨hs,hx⟩ ⟨ht,hy⟩)

Conclusion "划分的覆盖与不同块不交这两个性质现在都有证据。"

/-- 用公共点会导出矛盾来刻画集合不交。 -/
TheoremDoc Set.disjoint_left as "Set.disjoint_left" in "集合与划分"
NewTheorem Set.disjoint_left
