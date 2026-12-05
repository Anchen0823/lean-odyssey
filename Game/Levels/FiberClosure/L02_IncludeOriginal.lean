import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 2
Title "原集合总在补全中"
Introduction "绘图师对选中的位置集合 s 做了一次纤维补全。他首先想确认，原来的位置不会因为补全操作被删掉。\n\n任取 x∈s，使用 x 自己作为见证，观测值自然与自身相等。"

Statement {α β : Type*} (f : α → β) (s : Set α) : s ⊆ fiberHull f s := by
  Hint "引入任意 x 与成员证明 hx。构造补全成员所需的三个部分。"
  Hint (hidden := true) "`exact ⟨x,hx,rfl⟩`。"
  intro x hx
  exact ⟨x,hx,rfl⟩

Conclusion "补全具有扩张性：原集合总是包含在补全结果中。这一点不依赖 f 是单射还是满射。"

/-- 集合包含在自身像的原像中。 -/
TheoremDoc Set.subset_preimage_image as "Set.subset_preimage_image" in "集合与划分"
NewTheorem Set.subset_preimage_image
