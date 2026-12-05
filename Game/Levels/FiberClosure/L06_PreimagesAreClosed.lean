import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 6
Title "输出条件的原像已经补全"
Introduction "绘图师直接根据输出特征集合 u 筛选输入，得到原像 `f ⁻¹' u`。他想检查对这份筛选结果进行补全会不会再加入新的点。\n\n若 x 与一个已入选的 y 具有相同输出，那么 f x 也满足 u 的成员条件。反向则是补全的扩张性。"

Statement {α β : Type*} (f : α → β) (u : Set β) : fiberHull f (f ⁻¹' u)=f ⁻¹' u := by
  Hint "用两个包含证明相等。正向拆开补全见证，得到 y 的原像成员关系和观测等式。"
  Hint (hidden := true) "`change f x ∈ u` 后，用 `rw [← e]` 将目标换为 f y∈u，再使用 hy。"
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,e⟩
    change f x ∈ u
    rw [← e]
    exact hy
  · intro x hx
    exact ⟨x,hx,rfl⟩

Conclusion "仅由输出条件定义的输入集合已经包含完整的相关纤维，因此补全不会改变它。"

/-- 由输出条件取原像得到的集合已经在每个纤维上补全。 -/
theorem OdysseyHull.preimage {α β : Type*} (f : α → β) (u : Set β) : fiberHull f (f ⁻¹' u)=f ⁻¹' u :=
  MyGame.FiberClosure.level6 f u

/-- 由输出条件取原像得到的集合已经在每个纤维上补全。 -/
TheoremDoc OdysseyHull.preimage as "OdysseyHull.preimage" in "集合与划分"
NewTheorem OdysseyHull.preimage
