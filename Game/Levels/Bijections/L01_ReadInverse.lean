import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 1
Title "用逆映射识别输入"
Introduction "从 e x = y 恢复输入 x，再从恢复的输入推出原等式。\n\n相关练习：[把两种性质配对](../functions/8)、[后处理使划分变粗](../partitions/7)。"

Statement {α β : Type*} (e : α ≃ β) (x : α) (y : β) : e x = y ↔ x=e.symm y := by
  Hint "两条方向分别使用左右逆。输入 `constructor`。"
  Hint (hidden := true) "可把等式中的 y 或 x 代入后化简。"
  constructor
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro rfl`。"
    rintro rfl
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp`。"
    simp
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro rfl`。"
    rintro rfl
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp`。"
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
