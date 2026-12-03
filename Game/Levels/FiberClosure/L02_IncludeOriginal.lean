import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 2
Title "原集合总在补全中"
Introduction "证明原集合中的每个输入都属于由它得到的纤维补全。"

Statement {α β : Type*} (f : α → β) (s : Set α) : s ⊆ fiberHull f s := by
  Hint "使用 x 自身作为一个见证。"
  Hint (hidden := true) "这一步不需要映射单射或满射。"
  intro x hx
  exact ⟨x,hx,rfl⟩

Conclusion "补全过程永远保留原来已经选中的点。"

/-- 集合包含在自身像的原像中。 -/
TheoremDoc Set.subset_preimage_image as "Set.subset_preimage_image" in "集合与划分"
NewTheorem Set.subset_preimage_image
