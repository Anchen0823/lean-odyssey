import Game.Levels.FiberClosure.L06_PreimagesAreClosed
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 7
Title "识别已补全的观测条件"
Introduction "档案员现在反过来问：如果一个输入集合 s 在补全之后不变，它是否一定可以用某个输出条件表达？\n\n目标是双向等价。正向需要交出输出集合 u，反向则使用上一关的原像补全定理。"

Statement {α β : Type*} (f : α → β) (s : Set α) : fiberHull f s=s ↔ ∃ u : Set β, f ⁻¹' u=s := by
  Hint "正向考虑 s 的实际像 `f '' s`，其原像按定义就是补全。"
  Hint (hidden := true) "正向用 `⟨f '' s,eqn⟩`；反向取出 u 并替换 s，使用 `OdysseyHull.preimage f u`。"
  constructor
  · intro eqn
    exact ⟨f '' s,eqn⟩
  · rintro ⟨u,rfl⟩
    exact OdysseyHull.preimage f u

Conclusion "补全的固定点恰好是某个输出集合的原像。能够只用观测表达的筛选条件，就是不会再被纤维补全扩大的条件。"
