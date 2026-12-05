import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 2
Title "找到包含给定点的块"
Introduction "有一件新登记的物品 x，档案员要保证它不会被遗漏在分类之外。\n\n目标要求交出一个集合 s，同时证明它是 r 的等价类，并且 x 属于 s。选择以 x 自身为代表元的类，再利用等价关系的自反性。"

Statement {α : Type*} (r : Setoid α) (x : α) : ∃ s ∈ r.classes, x ∈ s := by
  Hint "用 `{y | r y x}` 作集合见证。它的类族成员条件与元素成员条件分别需要什么？"
  Hint (hidden := true) "`exact ⟨_,r.mem_classes x,r.refl' x⟩`。"
  exact ⟨_,r.mem_classes x,r.refl' x⟩

Conclusion "每个元素都落在至少一个等价类中。自反性保证以自身为代表元的类一定包含它。"

/-- 每个点恰好属于一个等价类。 -/
TheoremDoc Setoid.classes_eqv_classes as "Setoid.classes_eqv_classes" in "集合划分"
NewTheorem Setoid.classes_eqv_classes
