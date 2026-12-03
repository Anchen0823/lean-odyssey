import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 8
Title "挑战：拆解任意幂等映射"
Introduction "已知 p 在每个输入上满足 p(p x)=p x。把其像作为中间类型，构造分解及一侧的逆律。\n\n中间类型是像，其中的元素还带有属于像的证据。核对一侧逆律的复合顺序。 需要回看相关练习时，可打开[像外恢复值可以不同](../retractions/7)。"

Statement {α : Type*} (p : α → α) (idem : ∀ x, p (p x)=p x) : ∃ q : α → Set.range p, LeftInverse q Subtype.val ∧ ∀ x, (q x : α)=p x := by
  refine ⟨fun x => ⟨p x,x,rfl⟩,?_,fun _ => rfl⟩
  intro b
  apply Subtype.ext
  obtain ⟨x,hx⟩ := b.property
  change p b.val=b.val
  rw [← hx,idem]

Conclusion "所有幂等映射都能经由它自己的固定像分解。"

/-- 子类型中的两个元素只需比较底层值。 -/
TheoremDoc Subtype.ext as "Subtype.ext" in "函数与等价"
NewTheorem Subtype.ext
