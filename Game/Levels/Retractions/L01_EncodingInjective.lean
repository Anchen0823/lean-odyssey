import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 1
Title "可恢复的编码保持差异"
Introduction "给出了逐点恢复输入的等式。从编码值相等推出原输入相等。\n\n相关练习：[单射给出与值域的等价](../bijections/7)。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (x y : α) (same : embed x=embed y) : x=y := by
  Hint "给等式两边都应用恢复函数。输入 `exact recover.injective same`。"
  Hint (hidden := true) "用 recover 把编码再解码的结果换回原值。"
  exact recover.injective same

Conclusion "恢复函数的存在可以直接证明编码不会碰撞。"

/-- 先编码再解码能恢复每个原输入。 -/
DefinitionDoc Function.LeftInverse as "Function.LeftInverse" in "函数与等价"
NewDefinition Function.LeftInverse
