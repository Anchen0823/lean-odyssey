import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 1
Title "追踪同一纤维的见证"
Introduction "刻画给定输入 x 何时属于 s 的纤维补全，用 s 中另一个输入及两者观测相等作为证据。\n\n相关练习：[单射恢复输入集合](../setmaps/8)、[固定点就是合法编码](../retractions/5)。"

Statement {α β : Type*} (f : α → β) (s : Set α) (x : α) : x ∈ fiberHull f s ↔ ∃ y ∈ s, f y=f x := by
  Hint "先展开像的原像。输入 `rfl`。"
  Hint (hidden := true) "像中的成员有一个原始输入见证。"
  rfl

Conclusion "补全加入了所有与某个已选输入不可区分的输入。"

/-- 把每个入选点所在的整个观测纤维加入集合。 -/
DefinitionDoc OdysseySets.fiberHull as "OdysseySets.fiberHull" in "集合与划分"
NewDefinition OdysseySets.fiberHull
