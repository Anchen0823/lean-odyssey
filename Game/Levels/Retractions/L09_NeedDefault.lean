import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 9
Title "挑战：空输入类型的例外"
Introduction "档案员提出一个看似普遍的结论：只要编码单射，就一定存在从整个目标空间恢复输入的函数。工程师准备检查空类型的边界情况。\n\n这是独立反例挑战。`Empty` 没有任何元素，`Unit` 有唯一元素 `()`。请证明从空类型到单位类型的给定函数是单射，但没有全域左逆。"

Statement : Function.Injective (Empty.elim : Empty → Unit) ∧ ¬ ∃ g : Unit → Empty, LeftInverse g Empty.elim := by
  constructor
  · intro x
    exact Empty.elim x
  · rintro ⟨g,_⟩
    exact Empty.elim (g ())

Conclusion "空域中的单射性是空泛成立的，而从非空 Unit 返回 Empty 的函数无法构造。全域左逆在像外也必须返回一个输入，因此源类型非空可能是必要条件。"

/-- 从空类型定义到任意目标类型的函数。 -/
DefinitionDoc Empty.elim as "Empty.elim" in "函数与等价"
NewDefinition Empty.elim
