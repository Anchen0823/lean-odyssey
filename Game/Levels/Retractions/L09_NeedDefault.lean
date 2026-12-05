import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 9
Title "挑战：空输入类型的例外"
Introduction "给出一个单射，其目标非空但源类型为空。证明它不可能有左逆。\n\n单射的源类型为空，目标非空。留意假想的左逆必须从哪个类型向哪个类型取值。 需要回看相关练习时，可打开[像外恢复值可以不同](../retractions/7)。"

Statement : Function.Injective (Empty.elim : Empty → Unit) ∧ ¬ ∃ g : Unit → Empty, LeftInverse g Empty.elim := by
  constructor
  · intro x
    exact Empty.elim x
  · rintro ⟨g,_⟩
    exact Empty.elim (g ())

Conclusion "从单射选择全域左逆时，源类型的非空性可能是不可去掉的条件。"

/-- 从空类型定义到任意目标类型的函数。 -/
DefinitionDoc Empty.elim as "Empty.elim" in "函数与等价"
NewDefinition Empty.elim
