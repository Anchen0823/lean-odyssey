import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 3
Title "从双射恢复唯一输入"
Introduction "为指定输出给出原像，并证明它是所有候选中唯一的一个。"

Statement {α β : Type*} (e : α ≃ β) (y : β) : ∃! x : α, e x=y := by
  Hint "逆函数给出候选人，单射性给出唯一性。"
  Hint (hidden := true) "对两个原像比较它们的输出。"
  refine ⟨e.symm y,e.apply_symm_apply y,?_⟩
  intro x hx
  exact e.injective (hx.trans (Eq.symm (e.apply_symm_apply y)))

Conclusion "唯一原像比单纯的满射见证多一条唯一性结论。"

/-- 先取逆像再映回原输出。 -/
TheoremDoc Equiv.apply_symm_apply as "Equiv.apply_symm_apply" in "函数与等价"
NewTheorem Equiv.apply_symm_apply
