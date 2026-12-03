import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 6
Title "输出条件的原像已经补全"
Introduction "若一项筛选只依赖观测 f x，它对应的原像在纤维补全后保持原样。"

Statement {α β : Type*} (f : α → β) (u : Set β) : fiberHull f (f ⁻¹' u)=f ⁻¹' u := by
  Hint "在左侧取一个给出相同观测的原像见证。"
  Hint (hidden := true) "输入不同，但它们在 u 中的观测成员条件相同。"
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,e⟩
    change f x ∈ u
    rw [← e]
    exact hy
  · intro x hx
    exact ⟨x,hx,rfl⟩

Conclusion "所有由输出条件定义的输入类都无法再通过补全扩大。"

/-- 由输出条件取原像得到的集合已经在每个纤维上补全。 -/
theorem OdysseyHull.preimage {α β : Type*} (f : α → β) (u : Set β) : fiberHull f (f ⁻¹' u)=f ⁻¹' u :=
  MyGame.FiberClosure.level6 f u

/-- 由输出条件取原像得到的集合已经在每个纤维上补全。 -/
TheoremDoc OdysseyHull.preimage as "OdysseyHull.preimage" in "集合与划分"
NewTheorem OdysseyHull.preimage
