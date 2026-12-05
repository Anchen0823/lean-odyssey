import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 6
Title "恢复规则在像上唯一"
Introduction "两位工程师各自实现了解码器 g、h，并且都通过了对原编码 f 的左逆验证。档案员想判断两者是否会对合法编码给出不同结果。\n\n题面中的 y 已经属于 f 的实际值域，因此可以从它的成员证明中取得一个原输入 x。两份解码器都必须将 f x 恢复为 x。"

Statement {α β : Type*} (f : α → β) (g h : β → α) (lg : LeftInverse g f) (lh : LeftInverse h f) (y : β) (hy : y ∈ Set.range f) : g y=h y := by
  Hint "用 `obtain ⟨x,rfl⟩ := hy`，将 y 替换为 f x。"
  Hint (hidden := true) "`rw [lg,lh]`。"
  obtain ⟨x,rfl⟩ := hy
  rw [lg,lh]

Conclusion "在实际编码的像上，任何左逆都具有相同的取值。这个结论不要求 f 满射到整个编码空间。"
