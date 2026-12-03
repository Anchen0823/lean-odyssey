import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 1
Title "每个元素与自身相关"
Introduction "将等价关系的三个字段与相应的数学性质对应起来。\n\n相关练习：[把两种性质配对](../functions/8)。"

Statement (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x : α) : R x x := by
  Hint "此处两个输入相同，应取自反性字段。输入 `exact Equivalence.refl hR x`。"
  Hint (hidden := true) "Equivalence.refl hR x 直接给出 R x x。"
  exact Equivalence.refl hR x

Conclusion "自反性说明每个元素都是自己所在类的一个成员。"

/-- 若 h 证明 R 为等价关系，h.refl x 给出 R x x。 -/
TheoremDoc Equivalence.refl as "Equivalence.refl" in "函数与等价"
NewTheorem Equivalence.refl

/-- Equivalence R 由自反、对称、传递三个字段组成。 -/
DefinitionDoc Equivalence as "Equivalence（等价关系）" in "函数与等价"
NewDefinition Equivalence
