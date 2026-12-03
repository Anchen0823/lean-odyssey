import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 9
Title "挑战：用单点检测无损观测"
Introduction "若每个单点集在观测下补全后仍是它自身，证明观测函数单射；再证明逆命题。\n\n假设覆盖每一个单点，结论覆盖每一对输入；还需要从单射性返回单点条件。 需要回看相关练习时，可打开[识别已补全的观测条件](../fiberclosure/7)。"

Statement {α β : Type*} (f : α → β) : (∀ x : α, fiberHull f {x}={x}) ↔ Function.Injective f := by
  constructor
  · intro closed a b obs
    have member : a ∈ fiberHull f {b} := ⟨b,rfl,obs.symm⟩
    rw [closed b] at member
    exact member
  · intro injective x
    exact Set.preimage_image_eq _ injective

Conclusion "检测每一个单点已足以判断观测是否在整个输入空间中保留所有区别。"

/-- 单射使集合的像再取原像后恢复原集合。 -/
TheoremDoc Set.preimage_image_eq as "Set.preimage_image_eq" in "集合与划分"
NewTheorem Set.preimage_image_eq
