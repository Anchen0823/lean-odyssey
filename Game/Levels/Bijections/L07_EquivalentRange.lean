import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 7
Title "单射给出与值域的等价"
Introduction "把单射的目标限制到它实际到达的值，使正向计算保持原样。\n\n相关练习：[自反变换给出置换](../bijections/6)。"

Statement {α β : Type*} (f : α → β) (h : Function.Injective f) : ∃ e : α ≃ Set.range f, ∀ x, (e x).1=f x := by
  Hint "值域成员随身带有原像见证。"
  Hint (hidden := true) "Equiv.ofInjective 以实际值域作为目标。 输入 `exact ⟨Equiv.ofInjective f h,fun _ => rfl⟩`。"
  exact ⟨Equiv.ofInjective f h,fun _ => rfl⟩

Conclusion "两个不同输入不会在缩小值域后碰撞。"

/-- 单射的定义域等价于它实际达到的值域。 -/
DefinitionDoc Equiv.ofInjective as "Equiv.ofInjective" in "函数与等价"
NewDefinition Equiv.ofInjective
