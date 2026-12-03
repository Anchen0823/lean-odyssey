import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 5
Title "沿等价替换函数的定义域"
Introduction "把每个 α 上的函数变成 β 上的函数，要求在 e x 处仍给出原来在 x 处的值。"

Statement {α β γ : Type*} (e : α ≃ β) : ∃ h : (α → γ) ≃ (β → γ), ∀ (f : α → γ) (x : α), h f (e x)=f x := by
  Hint "要在 β 上取函数值，先用 e.symm 返回 α。"
  Hint (hidden := true) "Equiv.arrowCongr 同时运输定义域和值域。"
  refine ⟨Equiv.arrowCongr e (Equiv.refl γ),?_⟩
  intro f x
  change f (e.symm (e x))=f x
  rw [e.symm_apply_apply]

Conclusion "重标输入索引不会丢失任何函数。"

/-- 同时运输函数的定义域与值域。 -/
DefinitionDoc Equiv.arrowCongr as "Equiv.arrowCongr" in "函数与等价"

/-- 先正向应用再取逆像会返回输入。 -/
TheoremDoc Equiv.symm_apply_apply as "Equiv.symm_apply_apply" in "函数与等价"

NewTheorem Equiv.symm_apply_apply

/-- 在同一个类型上保持每个元素的恒等等价。 -/
DefinitionDoc Equiv.refl as "Equiv.refl" in "函数与等价"
NewDefinition Equiv.arrowCongr Equiv.refl
