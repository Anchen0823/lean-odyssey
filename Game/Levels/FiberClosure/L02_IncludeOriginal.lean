import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 2
Title "原集合总在补全中"
Introduction "证明原集合中的每个输入都属于由它得到的纤维补全。\n\n相关练习：[追踪同一纤维的见证](../fiberclosure/1)。"

Statement {α β : Type*} (f : α → β) (s : Set α) : s ⊆ fiberHull f s := by
  Hint "使用 x 自身作为一个见证。输入 `intro x hx`。"
  Hint (hidden := true) "这一步不需要映射单射或满射。"
  intro x hx
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{x},{hx},rfl⟩`。"
  exact ⟨x,hx,rfl⟩

Conclusion "补全过程永远保留原来已经选中的点。"

/-- 集合包含在自身像的原像中。 -/
TheoremDoc Set.subset_preimage_image as "Set.subset_preimage_image" in "集合与划分"
NewTheorem Set.subset_preimage_image
