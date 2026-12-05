import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 4
Title "第二次补全不会再加入新点"
Introduction "档案员已经把所有与原记录观测相同的位置都补入了集合。他想确认第二次执行补全是否还会产生新的位置。\n\n左侧双重补全包含两层见证。将两段观测相等通过传递性拼接，就能直接找到原集合中的见证。反向则使用扩张性。"

Statement {α β : Type*} (f : α → β) (s : Set α) : fiberHull f (fiberHull f s)=fiberHull f s := by
  Hint "用 `apply Set.Subset.antisymm` 将集合相等拆成两个包含。正向拆解两层存在证据。"
  Hint (hidden := true) "`rintro x ⟨y,⟨z,hz,e⟩,j⟩` 后用 `⟨z,hz,e.trans j⟩`；反向直接取 x 自身为见证。"
  apply Set.Subset.antisymm
  · rintro x ⟨y,⟨z,hz,e⟩,j⟩
    exact ⟨z,hz,e.trans j⟩
  · intro x hx
    exact ⟨x,hx,rfl⟩

Conclusion "纤维补全具有幂等性。扩张性、单调性和幂等性共同说明它是一个闭包运算；第一次补全已经包含全部相关纤维。"

/-- 两个集合相互包含时相等。 -/
TheoremDoc Set.Subset.antisymm as "Set.Subset.antisymm" in "集合与划分"
NewTheorem Set.Subset.antisymm
