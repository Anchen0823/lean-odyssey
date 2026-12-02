import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

namespace OdysseyTest.Retractions

/-- 可恢复的编码保持差异 -/
theorem encodingInjective {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (x y : α) (same : embed x=embed y) : x=y := by
  calc
    x = project (embed x) := (recover x).symm
    _ = project (embed y) := congrArg project same
    _ = y := recover y

/-- 恢复函数到达所有原输入 -/
theorem projectionOnto {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (x : α) : ∃ b, project b=x := by
  exact recover.surjective x

/-- 叠加两层可恢复编码 -/
theorem stackRecoveries {α β γ : Type*} (f : α → β) (g : β → γ) (back : β → α) (undo : γ → β) (hf : LeftInverse back f) (hg : LeftInverse undo g) : LeftInverse (back ∘ undo) (g ∘ f) := by
  exact hg.comp hf

/-- 投影重复执行保持不变 -/
theorem idempotentProjection {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (b : β) : embed (project (embed (project b)))=embed (project b) := by
  exact congrArg embed (recover (project b))

/-- 固定点就是合法编码 -/
theorem fixedIffImage {α β : Type*} (embed : α → β) (project : β → α) (recover : LeftInverse project embed) (b : β) : embed (project b)=b ↔ b ∈ Set.range embed := by
  constructor
  · exact fun h => ⟨_,h⟩
  · intro hb
    obtain ⟨x,hx⟩ := hb
    rw [← hx,recover]

/-- 恢复规则在像上唯一 -/
theorem fiberAgreement {α β : Type*} (f : α → β) (g h : β → α) (lg : LeftInverse g f) (lh : LeftInverse h f) (y : β) (hy : y ∈ Set.range f) : g y=h y := by
  obtain ⟨x,hx⟩ := hy
  rw [← hx]
  exact (lg x).trans (lh x).symm

/-- 像外恢复值可以不同 -/
theorem outsideMayDiffer : ∃ g h : Option ℕ → ℕ, LeftInverse g some ∧ LeftInverse h some ∧ g none ≠ h none := by
  refine ⟨fun x => x.getD 1,fun x => x.getD 2,?_,?_,?_⟩
  · intro x
    rfl
  · intro x
    rfl
  · decide

/-- 挑战：拆解任意幂等映射 -/
theorem splitIdempotent {α : Type*} (p : α → α) (idem : ∀ x, p (p x)=p x) : ∃ q : α → Set.range p, LeftInverse q Subtype.val ∧ ∀ x, (q x : α)=p x := by
  refine ⟨fun x => ⟨p x,⟨x,rfl⟩⟩,?_,fun _ => rfl⟩
  rintro ⟨y,⟨x,rfl⟩⟩
  exact Subtype.ext (idem x)

/-- 挑战：空输入类型的例外 -/
theorem needDefault : Function.Injective (Empty.elim : Empty → Unit) ∧ ¬ ∃ g : Unit → Empty, LeftInverse g Empty.elim := by
  constructor
  · intro x y _
    cases x
  · intro candidate
    obtain ⟨g,_⟩ := candidate
    cases g ()

end OdysseyTest.Retractions
