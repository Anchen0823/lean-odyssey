import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 1
Title "每个元素与自身相关"
Introduction "神殿的档案员不再按编号区分物品，而是用关系 R 判断两件物品是否属于同一类。\n\nLean 中 `R : α → α → Prop` 表示给两个 α 类型的元素，就得到一个命题。已知 `hR : Equivalence R`，意味着 R 满足自反、对称和传递三个性质。这关先从自反性开始。"

Statement (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x : α) : R x x := by
  Hint "目标的两个参数都是 x，需要等价关系的哪条性质？"
  Hint (hidden := true) "`Equivalence.refl hR x` 直接提供 R x x 的证明。"
  exact Equivalence.refl hR x

Conclusion "自反性保证每个元素与自己等价。`Equivalence` 把三个性质打包在一起，后面可以像读取字段一样分别取用。"

/-- 若 h 证明 R 为等价关系，h.refl x 给出 R x x。 -/
TheoremDoc Equivalence.refl as "Equivalence.refl" in "函数与等价"
NewTheorem Equivalence.refl

/-- Equivalence R 由自反、对称、传递三个字段组成。 -/
DefinitionDoc Equivalence as "Equivalence（等价关系）" in "函数与等价"
NewDefinition Equivalence
