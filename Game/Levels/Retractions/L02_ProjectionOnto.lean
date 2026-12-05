import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 2
Title "恢复函数到达所有原输入"
Introduction "给定希望恢复的 x，构造一个编码值 b 使 project b=x。\n\n相关练习：[可恢复的编码保持差异](../retractions/1)。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (x : α) : ∃ b, project b=x := by
  Hint "选取实际能由 x 编码得到的值。输入 `exact ⟨embed x,recover x⟩`。"
  Hint (hidden := true) "恢复等式就是此见证的证据。"
  exact ⟨embed x,recover x⟩

Conclusion "解码器在输入空间上满射。"

/-- 具有右逆的解码器满射。 -/
TheoremDoc Function.LeftInverse.surjective as "Function.LeftInverse.surjective" in "函数与等价"
NewTheorem Function.LeftInverse.surjective
