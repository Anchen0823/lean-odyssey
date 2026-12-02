import Game.Levels.FiberClosure.L06_PreimagesAreClosed
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 7
Title "识别已补全的观测条件"
Introduction "证明集合经补全后保持当且仅当它正好是某个输出条件的原像。"

Statement {α β : Type*} (f : α → β) (s : Set α) : fiberHull f s=s ↔ ∃ u : Set β, f ⁻¹' u=s := by
  Hint "正向可在输出端使用实际到达的像。"
  Hint (hidden := true) "反向应用前一关关于原像的定理。"
  constructor
  · intro eqn
    exact ⟨f '' s,eqn⟩
  · rintro ⟨u,rfl⟩
    exact OdysseyHull.preimage f u

Conclusion "闭集与可用观测表达的条件在这里是同一件事。"
