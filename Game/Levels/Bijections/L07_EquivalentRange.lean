import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 7
Title "单射给出与值域的等价"
Introduction "某条转运路线 f 能保证不同货物不会混淆，但有些目的编号永远到达不了。工程师只想对实际到达的目的地建立可逆系统。\n\n`Set.range f` 是所有实际输出组成的子类型，其中的元素带有属于值域的证明。把值域限制到这里后，单射自然可以成为双射。"

Statement {α β : Type*} (f : α → β) (h : Function.Injective f) : ∃ e : α ≃ Set.range f, ∀ x, (e x).1=f x := by
  Hint "查找 `Equiv.ofInjective`，它的目标类型恰好是 Set.range f。"
  Hint (hidden := true) "`exact ⟨Equiv.ofInjective f h,fun _ => rfl⟩`。"
  exact ⟨Equiv.ofInjective f h,fun _ => rfl⟩

Conclusion "单射不一定覆盖原值域，但必然与自己的实际像集建立等价。缩小目标范围可以补上原先缺少的满射性。"

/-- 单射的定义域等价于它实际达到的值域。 -/
DefinitionDoc Equiv.ofInjective as "Equiv.ofInjective" in "函数与等价"
NewDefinition Equiv.ofInjective
