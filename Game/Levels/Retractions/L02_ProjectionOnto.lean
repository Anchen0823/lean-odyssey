import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 2
Title "恢复函数到达所有原输入"
Introduction "调度员希望确认恢复函数能够输出每一个原始编号 x，即使并非所有编码空间中的记录都合法。\n\n目标要求一个编码值 b，使 project b=x。可以选取 x 自己的编码，并使用恢复等式验证。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (x : α) : ∃ b, project b=x := by
  Hint "需要的见证属于 β，而 x 属于 α。已有哪个函数能将 x 送到 β？"
  Hint (hidden := true) "`exact ⟨embed x,recover x⟩`。"
  exact ⟨embed x,recover x⟩

Conclusion "左逆关系同时保证 embed 单射和 project 满射。两种结论关注的函数不同，不能交换它们。"

/-- 具有右逆的解码器满射。 -/
TheoremDoc Function.LeftInverse.surjective as "Function.LeftInverse.surjective" in "函数与等价"
NewTheorem Function.LeftInverse.surjective
