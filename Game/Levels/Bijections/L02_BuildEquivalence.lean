import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 2
Title "用两个方向构造等价"
Introduction "工程师设计了正向转换 f 和反向转换 g，并已验证两种往返操作都恢复原值。他希望将这些信息封装成一个 Lean 的等价对象。\n\n`Equiv` 的核心字段是正向函数、逆函数、左逆证明与右逆证明。题目还要求核验封装后的正向函数确实是 f。"

Statement {α β : Type*} (f : α → β) (g : β → α) (left : Function.LeftInverse g f) (right : Function.RightInverse g f) : ∃ e : α ≃ β, ∀ x, e x = f x := by
  Hint "先构造一个 α ≃ β，利用给出的 f、g、left、right 填写字段。"
  Hint (hidden := true) "`exact ⟨⟨f,g,left,right⟩,fun _ => rfl⟩`。"
  exact ⟨⟨f,g,left,right⟩,fun _ => rfl⟩

Conclusion "双射可以通过两套互逆的函数来具体构造。完成封装后，可以像调用普通函数那样使用 e x。"

/-- 从具有双射证据的函数构造等价。 -/
DefinitionDoc Equiv.ofBijective as "Equiv.ofBijective" in "函数与等价"
NewDefinition Equiv.ofBijective
