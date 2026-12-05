import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 5
Title "补全与并集交换"
Introduction "证明先将两批输入合并再补全，所得集合等于两批分别补全再合并。\n\n相关练习：[第二次补全不会再加入新点](../fiberclosure/4)。"

Statement {α β : Type*} (f : α → β) (s t : Set α) : fiberHull f (s ∪ t)=fiberHull f s ∪ fiberHull f t := by
  Hint "像与原像都保持并集。输入 `simp only [fiberHull,Set.image_union,Set.preimage_union]`。"
  Hint (hidden := true) "也可以按见证来自左边还是右边分情况。"
  simp only [fiberHull,Set.image_union,Set.preimage_union]

Conclusion "两批观测中的任一条见证都足以使点被补全。"

/-- 像保持并集。 -/
TheoremDoc Set.image_union as "Set.image_union" in "集合与划分"

/-- 原像保持并集。 -/
TheoremDoc Set.preimage_union as "Set.preimage_union" in "集合与划分"
NewTheorem Set.image_union Set.preimage_union
