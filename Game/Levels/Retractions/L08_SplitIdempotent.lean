import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 8
Title "挑战：拆解任意幂等映射"
Introduction "维修师手中只有一个幂等映射 p，不知道它是否来自某个编码与恢复系统。现在希望将其分解为先进入实际像集，再将像集元素读回原类型。\n\n这是独立挑战。`Set.range p` 的元素带有来自 p 的见证，`Subtype.val` 取出其原始值。请构造题面中的 q 及相应左逆证明。"

Statement {α : Type*} (p : α → α) (idem : ∀ x, p (p x)=p x) : ∃ q : α → Set.range p, LeftInverse q Subtype.val ∧ ∀ x, (q x : α)=p x := by
  refine ⟨fun x => ⟨p x,x,rfl⟩,?_,fun _ => rfl⟩
  intro b
  apply Subtype.ext
  obtain ⟨x,hx⟩ := b.property
  change p b.val=b.val
  rw [← hx,idem]

Conclusion "幂等性保证像上的元素都是固定点。将 p 的输出封装进像集，就能得到一侧的逆律，并将原映射分解为到像的映射与包含映射。"

/-- 子类型中的两个元素只需比较底层值。 -/
TheoremDoc Subtype.ext as "Subtype.ext" in "函数与等价"
NewTheorem Subtype.ext
