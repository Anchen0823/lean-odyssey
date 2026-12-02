import OdysseySets

open OdysseySets

namespace OdysseyTest.FiberClosure

/-- 追踪同一纤维的见证 -/
theorem fiberWitness {α β : Type*} (f : α → β) (s : Set α) (x : α) : x ∈ fiberHull f s ↔ ∃ y ∈ s, f y=f x := by
  constructor <;> intro h <;> exact h

/-- 原集合总在补全中 -/
theorem includeOriginal {α β : Type*} (f : α → β) (s : Set α) : s ⊆ fiberHull f s := by
  exact Set.subset_preimage_image f s

/-- 放大输入集合保持包含 -/
theorem growInput {α β : Type*} (f : α → β) (s t : Set α) (st : s ⊆ t) : fiberHull f s ⊆ fiberHull f t := by
  exact Set.preimage_mono (Set.image_mono st)

/-- 第二次补全不会再加入新点 -/
theorem saturateOnce {α β : Type*} (f : α → β) (s : Set α) : fiberHull f (fiberHull f s)=fiberHull f s := by
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,e⟩,j⟩
    exact ⟨z,hz,e.trans j⟩
  · exact fun hx => ⟨x,hx,rfl⟩

/-- 补全与并集交换 -/
theorem combineObservations {α β : Type*} (f : α → β) (s t : Set α) : fiberHull f (s ∪ t)=fiberHull f s ∪ fiberHull f t := by
  ext x
  constructor
  · rintro ⟨y,hy,e⟩
    rcases hy with a | b
    · exact Or.inl ⟨y,a,e⟩
    · exact Or.inr ⟨y,b,e⟩
  · rintro (⟨y,a,e⟩ | ⟨y,b,e⟩)
    · exact ⟨y,Or.inl a,e⟩
    · exact ⟨y,Or.inr b,e⟩

/-- 输出条件的原像已经补全 -/
theorem preimagesAreClosed {α β : Type*} (f : α → β) (u : Set β) : fiberHull f (f ⁻¹' u)=f ⁻¹' u := by
  ext x
  constructor
  · rintro ⟨y,(hy : f y ∈ u),e⟩
    change f x ∈ u
    exact e ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

/-- 识别已补全的观测条件 -/
theorem recognizeClosed {α β : Type*} (f : α → β) (s : Set α) : fiberHull f s=s ↔ ∃ u : Set β, f ⁻¹' u=s := by
  constructor
  · exact fun eqn => ⟨f '' s,eqn⟩
  · rintro ⟨u,hu⟩
    rw [← hu,preimagesAreClosed]

/-- 挑战：补全不总与交集交换 -/
theorem intersectionGap : ∃ (f : Bool → Unit) (s t : Set Bool), fiberHull f (s ∩ t) ≠ fiberHull f s ∩ fiberHull f t := by
  refine ⟨fun _ => (),{true},{false},?_⟩
  intro equal
  have right : true ∈ fiberHull (fun _ : Bool => ()) {true} ∩ fiberHull (fun _ : Bool => ()) {false} := ⟨⟨true,rfl,rfl⟩,⟨false,rfl,rfl⟩⟩
  have left := equal.symm ▸ right
  obtain ⟨y,hy,_⟩ := left
  exact Bool.false_ne_true (hy.2.symm.trans hy.1)

/-- 挑战：用单点检测无损观测 -/
theorem singletonDetection {α β : Type*} (f : α → β) : (∀ x : α, fiberHull f {x}={x}) ↔ Function.Injective f := by
  constructor
  · intro fixed x y same
    have obs : y ∈ fiberHull f {x} := ⟨x,rfl,same⟩
    rw [fixed x] at obs
    exact Eq.symm (show y=x from obs)
  · intro inj a
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      exact inj e ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩

end OdysseyTest.FiberClosure
