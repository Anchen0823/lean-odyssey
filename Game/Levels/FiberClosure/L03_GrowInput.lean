import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 3
Title "放大输入集合保持包含"
Introduction "若原集合包含在另一集合中，证明在同一观测下补全后仍保持相同方向的包含。"

Statement {α β : Type*} (f : α → β) (s t : Set α) (st : s ⊆ t) : fiberHull f s ⊆ fiberHull f t := by
  Hint "从左侧取一个原集合见证。"
  Hint (hidden := true) "在更大的输入集中可以复用同一个见证。"
  rintro x ⟨y,hy,e⟩
  exact ⟨y,st hy,e⟩

Conclusion "单调性可用于在不同初始信息量之间比较补全。"

/-- 原像保持输入集合的包含关系。 -/
TheoremDoc Set.preimage_mono as "Set.preimage_mono" in "集合与划分"

/-- 像保持源集合的包含关系。 -/
TheoremDoc Set.image_mono as "Set.image_mono" in "集合与划分"
NewTheorem Set.preimage_mono Set.image_mono
