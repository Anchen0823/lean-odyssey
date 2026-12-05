import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 2
Title "用两个方向构造等价"
Introduction "已给定往返函数及其左右逆证据，把它们打包并验证正向计算。\n\n相关练习：[用逆映射识别输入](../bijections/1)。"

Statement {α β : Type*} (f : α → β) (g : β → α) (left : Function.LeftInverse g f) (right : Function.RightInverse g f) : ∃ e : α ≃ β, ∀ x, e x = f x := by
  Hint "Equiv 包含两个方向的函数和两个复合恒等式。"
  Hint (hidden := true) "可以按顺序给出四个字段。 输入 `exact ⟨⟨f,g,left,right⟩,fun _ => rfl⟩`。"
  exact ⟨⟨f,g,left,right⟩,fun _ => rfl⟩

Conclusion "构造好的等价可以作为普通函数直接应用。"

/-- 从具有双射证据的函数构造等价。 -/
DefinitionDoc Equiv.ofBijective as "Equiv.ofBijective" in "函数与等价"
NewDefinition Equiv.ofBijective
