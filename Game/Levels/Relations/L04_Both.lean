import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 4
Title "同时满足两种等价关系"
Introduction "将两套分类标准取交集，检验得到的关系是否仍是等价关系。"

Statement (α : Type) (R S : α → α → Prop) (hr : Equivalence R) (hs : Equivalence S) : Equivalence (fun x y => R x y ∧ S x y) := by
  Hint "每个字段的目标是两项事实，用相应的原关系分别证明。"
  Hint (hidden := true) "传递性中，两份合取的第一项走 R 路线，第二项走 S 路线。"
  constructor
  · intro x
    exact ⟨hr.refl x, hs.refl x⟩
  · intro x y h
    exact ⟨hr.symm h.1, hs.symm h.2⟩
  · intro x y z h k
    exact ⟨hr.trans h.1 k.1, hs.trans h.2 k.2⟩

Conclusion "同时满足两种标准会把等价类细分。"
