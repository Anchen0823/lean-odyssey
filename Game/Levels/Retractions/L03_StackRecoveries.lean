import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 3
Title "叠加两层可恢复编码"
Introduction "通信站将编码分成两级：先 f，再 g。每一级都有自己的恢复函数，工程师想验证整个流水线可以撤销。\n\n正向复合是 `g ∘ f`，恢复顺序必须反过来，先 undo，再 back。展开左逆定义后，依次消去两次编码。"

Statement {α β γ : Type*} (f : α → β) (g : β → γ) (back : β → α) (undo : γ → β) (hf : LeftInverse back f) (hg : LeftInverse undo g) : LeftInverse (back ∘ undo) (g ∘ f) := by
  Hint "引入 x，用 `change back (undo (g (f x)))=x` 展开两个复合。"
  Hint (hidden := true) "`rw [hg,hf]`，先撤销外层，再撤销内层。"
  intro x
  change back (undo (g (f x)))=x
  rw [hg,hf]

Conclusion "复合编码的恢复程序由各级恢复函数按逆序组成。这与此前函数复合及群中乘积取逆的次序一致。"

/-- 可恢复函数可以按逆序组合恢复器。 -/
TheoremDoc Function.LeftInverse.comp as "Function.LeftInverse.comp" in "函数与等价"
NewTheorem Function.LeftInverse.comp
