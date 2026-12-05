import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 5
Title "沿等价替换函数的定义域"
Introduction "档案员将所有位置的编号从 α 改为 β，编号转换 e 可以逆转。他要同步搬运每一份以位置为输入的函数记录，而不能改变原来的读数。\n\n`Equiv.arrowCongr` 可以沿等价转换函数的定义域和值域。本关仅改变定义域，γ 中的函数值保持原样。"

Statement {α β γ : Type*} (e : α ≃ β) : ∃ h : (α → γ) ≃ (β → γ), ∀ (f : α → γ) (x : α), h f (e x)=f x := by
  Hint "用 `Equiv.arrowCongr e (Equiv.refl γ)` 构造函数类型之间的等价，再留下计算性质。"
  Hint (hidden := true) "`change f (e.symm (e x))=f x` 后，用 `rw [e.symm_apply_apply]`。"
  refine ⟨Equiv.arrowCongr e (Equiv.refl γ),?_⟩
  intro f x
  change f (e.symm (e x))=f x
  rw [e.symm_apply_apply]

Conclusion "换用可逆的输入编号不会丢失函数信息。新函数在 β 中读取编号时，需要先通过 e.symm 回到原来的 α。"

/-- 同时运输函数的定义域与值域。 -/
DefinitionDoc Equiv.arrowCongr as "Equiv.arrowCongr" in "函数与等价"

/-- 先正向应用再取逆像会返回输入。 -/
TheoremDoc Equiv.symm_apply_apply as "Equiv.symm_apply_apply" in "函数与等价"

NewTheorem Equiv.symm_apply_apply

/-- 在同一个类型上保持每个元素的恒等等价。 -/
DefinitionDoc Equiv.refl as "Equiv.refl" in "函数与等价"
NewDefinition Equiv.arrowCongr Equiv.refl
