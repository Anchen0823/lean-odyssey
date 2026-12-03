import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 1
Title "用逆映射识别输入"
Introduction "从 e x = y 恢复输入 x，再从恢复的输入推出原等式。"

Statement {α β : Type*} (e : α ≃ β) (x : α) (y : β) : e x = y ↔ x=e.symm y := by
  Hint "两条方向分别使用左右逆。"
  Hint (hidden := true) "可把等式中的 y 或 x 代入后化简。"
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

Conclusion "一个等价不仅保证存在逆，还给出具体的逆。"

/-- 保存正向、逆向函数及两个复合恒等式。 -/
DefinitionDoc Equiv as "Equiv" in "函数与等价"

/-- 将输入等于逆像与其正向输出等式联系起来。 -/
TheoremDoc Equiv.eq_symm_apply as "Equiv.eq_symm_apply" in "函数与等价"

NewTheorem Equiv.eq_symm_apply

/-- 把一个等价的正向与逆向交换，得到反方向的等价。 -/
DefinitionDoc Equiv.symm as "Equiv.symm" in "函数与等价"
NewDefinition Equiv Equiv.symm
