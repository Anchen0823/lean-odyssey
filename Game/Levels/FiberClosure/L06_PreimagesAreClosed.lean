import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 6
Title "输出条件的原像已经补全"
Introduction "若一项筛选只依赖观测 f x，它对应的原像在纤维补全后保持原样。\n\n相关练习：[补全与并集交换](../fiberclosure/5)。"

Statement {α β : Type*} (f : α → β) (u : Set β) : fiberHull f (f ⁻¹' u)=f ⁻¹' u := by
  Hint "在左侧取一个给出相同观测的原像见证。输入 `apply Set.Subset.antisymm`。"
  Hint (hidden := true) "输入不同，但它们在 u 中的观测成员条件相同。"
  apply Set.Subset.antisymm
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro x ⟨y,hy,e⟩`。"
    rintro x ⟨y,hy,e⟩
    Hint (strict := true) "把目标换成按定义等价的写法，使下一条规则的输入或输出容易辨认。输入 `change f {x} ∈ u`。"
    change f x ∈ u
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [← {e}]`。"
    rw [← e]
    Hint (strict := true) "对照左栏与目标。`{hy}` 的类型正好是要交出的结论。输入 `exact {hy}`。"
    exact hy
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x hx`。"
    intro x hx
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{x},{hx},rfl⟩`。"
    exact ⟨x,hx,rfl⟩

Conclusion "所有由输出条件定义的输入类都无法再通过补全扩大。"

/-- 由输出条件取原像得到的集合已经在每个纤维上补全。 -/
theorem OdysseyHull.preimage {α β : Type*} (f : α → β) (u : Set β) : fiberHull f (f ⁻¹' u)=f ⁻¹' u :=
  MyGame.FiberClosure.level6 f u

/-- 由输出条件取原像得到的集合已经在每个纤维上补全。 -/
TheoremDoc OdysseyHull.preimage as "OdysseyHull.preimage" in "集合与划分"
NewTheorem OdysseyHull.preimage
