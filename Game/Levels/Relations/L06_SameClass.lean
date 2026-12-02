import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 6
Title "怎样判定同一个类"
Introduction "证明两个元素等价，当且仅当它们拥有相同的相关元素。"

Statement (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x y : α) : R x y ↔ ∀ z, R x z ↔ R y z := by
  Hint "正向使用对称和传递；反向把全称条件具体化到 y。"
  Hint (hidden := true) "若 all y : R x y ↔ R y y，则从 hR.refl y 沿 .mpr 返回。"
  constructor
  · intro h z
    constructor
    · intro hx
      exact hR.trans (hR.symm h) hx
    · intro hy
      exact hR.trans h hy
  · intro all
    exact (all y).mpr (hR.refl y)

Conclusion "等价类相等可以逐点判断。反向只需把自反性代入一个合适的点。"
