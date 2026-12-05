import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 1
Title "追踪同一纤维的见证"
Introduction "绘图师只能观察输入 x 的特征 f x，无法直接区分拥有相同特征的不同位置。为了描述这种信息不足，课程定义 `fiberHull f s`，即先取 s 的像，再取该像的原像。\n\n成员证明需要一个原集合中的见证 y，以及 f y=f x 的观测等式。"

Statement {α β : Type*} (f : α → β) (s : Set α) (x : α) : x ∈ fiberHull f s ↔ ∃ y ∈ s, f y=f x := by
  Hint "先展开 `fiberHull`，再展开像与原像的成员关系。"
  Hint (hidden := true) "两边按定义相同，使用 `rfl`。"
  rfl

Conclusion "纤维补全将所有与 s 中某个元素无法区分的位置纳入集合。这是对观测信息的补全，而不是对几何空间作拓扑闭包。"

/-- 把每个入选点所在的整个观测纤维加入集合。 -/
DefinitionDoc OdysseySets.fiberHull as "OdysseySets.fiberHull" in "集合与划分"
NewDefinition OdysseySets.fiberHull
