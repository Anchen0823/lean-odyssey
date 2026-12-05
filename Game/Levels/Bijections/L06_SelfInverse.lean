import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 6
Title "自反变换给出置换"
Introduction "同一变换做两次回到原点。把它作为自身的正向函数和逆函数。\n\n相关练习：[沿等价替换函数的定义域](../bijections/5)。"

Statement {α : Type*} (f : α → α) (h : Function.Involutive f) : ∃ e : α ≃ α, ∀ x, e x=f x ∧ e.symm x=f x := by
  Hint "两个逆向性质现在是同一个恒等式。"
  Hint (hidden := true) "把四个字段填写为 f、f、h、h。 输入 `exact ⟨⟨f,f,h,h⟩,fun _ => ⟨rfl,rfl⟩⟩`。"
  exact ⟨⟨f,f,h,h⟩,fun _ => ⟨rfl,rfl⟩⟩

Conclusion "交换两个位置是一个常见的自逆置换。"

/-- 一个函数连续应用两次等于原输入。 -/
DefinitionDoc Function.Involutive as "Function.Involutive" in "函数与等价"
NewDefinition Function.Involutive
