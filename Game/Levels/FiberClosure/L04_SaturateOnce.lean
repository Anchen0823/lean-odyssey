import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 4
Title "第二次补全不会再加入新点"
Introduction "证明对同一映射、同一集合连续补全两次得到的集合等于补全一次。"

Statement {α β : Type*} (f : α → β) (s : Set α) : fiberHull f (fiberHull f s)=fiberHull f s := by
  Hint "双重见证中有两段观测相等证据。"
  Hint (hidden := true) "用相等的传递性将它们缩成一段。"
  apply Set.Subset.antisymm
  · rintro x ⟨y,⟨z,hz,e⟩,j⟩
    exact ⟨z,hz,e.trans j⟩
  · intro x hx
    exact ⟨x,hx,rfl⟩

Conclusion "扩张性、单调性与幂等性一起使它成为一个闭包运算。"

/-- 两个集合相互包含时相等。 -/
TheoremDoc Set.Subset.antisymm as "Set.Subset.antisymm" in "集合与划分"
NewTheorem Set.Subset.antisymm
