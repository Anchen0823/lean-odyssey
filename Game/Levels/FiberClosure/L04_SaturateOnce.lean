import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 4
Title "第二次补全不会再加入新点"
Introduction "证明对同一映射、同一集合连续补全两次得到的集合等于补全一次。\n\n相关练习：[放大输入集合保持包含](../fiberclosure/3)。"

Statement {α β : Type*} (f : α → β) (s : Set α) : fiberHull f (fiberHull f s)=fiberHull f s := by
  Hint "双重见证中有两段观测相等证据。输入 `apply Set.Subset.antisymm`。"
  Hint (hidden := true) "用相等的传递性将它们缩成一段。"
  apply Set.Subset.antisymm
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro x ⟨y,⟨z,hz,e⟩,j⟩`。"
    rintro x ⟨y,⟨z,hz,e⟩,j⟩
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{z},{hz},{e}.trans {j}⟩`。"
    exact ⟨z,hz,e.trans j⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x hx`。"
    intro x hx
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{x},{hx},rfl⟩`。"
    exact ⟨x,hx,rfl⟩

Conclusion "扩张性、单调性与幂等性一起使它成为一个闭包运算。"

/-- 两个集合相互包含时相等。 -/
TheoremDoc Set.Subset.antisymm as "Set.Subset.antisymm" in "集合与划分"
NewTheorem Set.Subset.antisymm
