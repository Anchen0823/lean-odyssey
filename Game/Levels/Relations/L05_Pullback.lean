import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 5
Title "沿函数拉回关系"
Introduction "将输出空间的等价关系拉回输入空间。"

Statement (α β : Type) (f : α → β) (R : β → β → Prop) (hR : Equivalence R) : Equivalence (fun x y => R (f x) (f y)) := by
  Hint "要在 α 上比较 x 和 y，实际检验的是 β 上的 f x 与 f y。"
  Hint (hidden := true) "hR.refl (f x) 已经是新关系在 x 处的自反证据。"
  constructor
  · intro x
    exact hR.refl (f x)
  · intro x y h
    exact hR.symm h
  · intro x y z h k
    exact hR.trans h k

Conclusion "输出相等的例子只是取 R 为等号的特例。"
