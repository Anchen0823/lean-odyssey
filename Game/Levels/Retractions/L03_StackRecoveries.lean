import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 3
Title "叠加两层可恢复编码"
Introduction "若两次编码各有左逆，构造能撤销整体流水线的函数，并验证其计算顺序。"

Statement {α β γ : Type*} (f : α → β) (g : β → γ) (back : β → α) (undo : γ → β) (hf : LeftInverse back f) (hg : LeftInverse undo g) : LeftInverse (back ∘ undo) (g ∘ f) := by
  Hint "最后施加的编码应当最先撤销。"
  Hint (hidden := true) "先用 hg 处理外层，再用 hf 处理内层。"
  intro x
  change back (undo (g (f x)))=x
  rw [hg,hf]

Conclusion "多个可恢复字段可以按逆顺序组合其恢复程序。"

/-- 可恢复函数可以按逆序组合恢复器。 -/
TheoremDoc Function.LeftInverse.comp as "Function.LeftInverse.comp" in "函数与等价"
NewTheorem Function.LeftInverse.comp
