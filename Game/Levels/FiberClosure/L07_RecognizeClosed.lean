import Game.Levels.FiberClosure.L06_PreimagesAreClosed
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 7
Title "识别已补全的观测条件"
Introduction "证明集合经补全后保持当且仅当它正好是某个输出条件的原像。\n\n相关练习：[输出条件的原像已经补全](../fiberclosure/6)。"

Statement {α β : Type*} (f : α → β) (s : Set α) : fiberHull f s=s ↔ ∃ u : Set β, f ⁻¹' u=s := by
  Hint "正向可在输出端使用实际到达的像。输入 `constructor`。"
  Hint (hidden := true) "反向应用前一关关于原像的定理。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro eqn`。"
    intro eqn
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨f '' s,{eqn}⟩`。"
    exact ⟨f '' s,eqn⟩
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨u,rfl⟩`。"
    rintro ⟨u,rfl⟩
    Hint (strict := true) "这一步可用 `OdysseyHull.preimage`。由输出条件取原像得到的集合已经在每个纤维上补全。输入 `exact OdysseyHull.preimage f {u}`。"
    exact OdysseyHull.preimage f u

Conclusion "闭集与可用观测表达的条件在这里是同一件事。"
