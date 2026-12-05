import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 5
Title "固定点就是合法编码"
Introduction "转运站希望判断一条收到的记录是否是实际编码，而不另外保存所有合法记录。\n\n如果先解码再编码得到原记录，它就属于 embed 的值域。反过来，如果记录确实来自某个输入，左逆关系保证往返处理保持原样。"

Statement {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (b : β) : embed (project b)=b ↔ b ∈ Set.range embed := by
  Hint "拆开 ↔。正向用 project b 构造值域见证；反向从值域成员取出原输入。"
  Hint (hidden := true) "正向使用 `⟨project b,h⟩`；反向 `rintro ⟨x,rfl⟩` 后用 `rw [recover]`。"
  constructor
  · intro h
    exact ⟨project b,h⟩
  · rintro ⟨x,rfl⟩
    rw [recover]

Conclusion "幂等映射的固定点正是合法编码。它可以作为一种数学上的编码合法性判据。"
