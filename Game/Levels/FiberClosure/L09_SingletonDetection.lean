import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 9
Title "挑战：用单点检测无损观测"
Introduction "绘图师希望检测观测是否完全保留输入差异。他提出一项局部测试：检查每个单点集合在补全后是否仍然只有原来的点。\n\n这是独立综合挑战。请证明这项测试对所有输入成立，恰好等价于 f 是单射。"

Statement {α β : Type*} (f : α → β) : (∀ x : α, fiberHull f {x}={x}) ↔ Function.Injective f := by
  constructor
  · intro closed a b obs
    have member : a ∈ fiberHull f {b} := ⟨b,rfl,obs.symm⟩
    rw [closed b] at member
    exact member
  · intro injective x
    exact Set.preimage_image_eq _ injective

Conclusion "如果两个输入观测相等，它们会进入同一个单点的补全；单点不扩大就迫使输入相等。反过来，单射保证先取像再取原像恢复任意集合。"

/-- 单射使集合的像再取原像后恢复原集合。 -/
TheoremDoc Set.preimage_image_eq as "Set.preimage_image_eq" in "集合与划分"
NewTheorem Set.preimage_image_eq
