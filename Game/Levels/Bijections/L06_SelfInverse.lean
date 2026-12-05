import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 6
Title "自反变换给出置换"
Introduction "转运站有一种特殊的交换装置：连续执行两次，就恢复原编号。\n\n`Function.Involutive f` 表示 `∀ x, f (f x) = x`。这种自逆变换可以同时充当等价的正向函数与逆函数，两项逆性质都来自同一证明。"

Statement {α : Type*} (f : α → α) (h : Function.Involutive f) : ∃ e : α ≃ α, ∀ x, e x=f x ∧ e.symm x=f x := by
  Hint "构造等价时，正向与逆向函数都选 f，两个往返证书都选 h。"
  Hint (hidden := true) "用 `exact ⟨⟨f,f,h,h⟩,fun _ => ⟨rfl,rfl⟩⟩`。"
  exact ⟨⟨f,f,h,h⟩,fun _ => ⟨rfl,rfl⟩⟩

Conclusion "自逆变换是一种置换。例如交换两件物品的位置，再交换一次，就回到原来的状态。"

/-- 一个函数连续应用两次等于原输入。 -/
DefinitionDoc Function.Involutive as "Function.Involutive" in "函数与等价"
NewDefinition Function.Involutive
