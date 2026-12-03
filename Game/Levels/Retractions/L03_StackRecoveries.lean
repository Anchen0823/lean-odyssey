import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 3
Title "叠加两层可恢复编码"
Introduction "若两次编码各有左逆，构造能撤销整体流水线的函数，并验证其计算顺序。\n\n相关练习：[恢复函数到达所有原输入](../retractions/2)。"

Statement {α β γ : Type*} (f : α → β) (g : β → γ) (back : β → α) (undo : γ → β) (hf : LeftInverse back f) (hg : LeftInverse undo g) : LeftInverse (back ∘ undo) (g ∘ f) := by
  Hint "最后施加的编码应当最先撤销。输入 `intro x`。"
  Hint (hidden := true) "先用 hg 处理外层，再用 hf 处理内层。"
  intro x
  Hint (strict := true) "把目标换成按定义等价的写法，使下一条规则的输入或输出容易辨认。输入 `change back (undo (g (f {x})))={x}`。"
  change back (undo (g (f x)))=x
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [hg,hf]`。"
  rw [hg,hf]

Conclusion "多个可恢复字段可以按逆顺序组合其恢复程序。"

/-- 可恢复函数可以按逆序组合恢复器。 -/
TheoremDoc Function.LeftInverse.comp as "Function.LeftInverse.comp" in "函数与等价"
NewTheorem Function.LeftInverse.comp
