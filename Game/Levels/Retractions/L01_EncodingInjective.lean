import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 1
Title "可恢复的编码保持差异"
Introduction "函数之城的工程师设计了一套编码 embed 和恢复函数 project，并保证每个原始输入都能恢复。\n\n`LeftInverse project embed` 表示对任意 x，都有 project(embed x)=x。若两个编码相等，可以给两边应用同一个恢复函数。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (x y : α) (same : embed x=embed y) : x=y := by
  Hint "现有 recover 是左逆证明；看看它能否直接提供 embed 的单射性。"
  Hint (hidden := true) "`exact recover.injective same`。"
  exact recover.injective same

Conclusion "能够完全恢复输入的编码必然单射。左逆的存在本身就是无碰撞证据，不必枚举任何编码值。"

/-- 先编码再解码能恢复每个原输入。 -/
DefinitionDoc Function.LeftInverse as "Function.LeftInverse" in "函数与等价"
NewDefinition Function.LeftInverse
