import Mathlib.Order.Setoid.Partition

namespace OdysseyTest.Partitions

/-- 以代表元写出一个类 -/
theorem representativeClass {α : Type*} (r : Setoid α) (y : α) : {x | r x y} ∈ r.classes := by
  exact ⟨y,rfl⟩

/-- 找到包含给定点的块 -/
theorem partitionCover {α : Type*} (r : Setoid α) (x : α) : ∃ s ∈ r.classes, x ∈ s := by
  exact (Setoid.classes_eqv_classes (r := r) x).exists

/-- 一个点决定唯一的块 -/
theorem uniqueBlock {α : Type*} (r : Setoid α) (x : α) {s t : Set α} (hs : s ∈ r.classes) (ht : t ∈ r.classes) (hxs : x ∈ s) (hxt : x ∈ t) : s=t := by
  exact Setoid.eq_of_mem_eqv_class (fun a => Setoid.classes_eqv_classes (r := r) a) hs hxs ht hxt

/-- 不同块互不相交 -/
theorem disjointBlocks {α : Type*} (r : Setoid α) {s t : Set α} (hs : s ∈ r.classes) (ht : t ∈ r.classes) (hne : s ≠ t) : Disjoint s t := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne (Setoid.eq_of_mem_eqv_class (fun a => Setoid.classes_eqv_classes (r := r) a) hs hx ht hy)

/-- 在同一块中重建关系 -/
theorem sharingABlock {α : Type*} (r : Setoid α) (x y : α) : r x y ↔ ∃ s ∈ r.classes, x ∈ s ∧ y ∈ s := by
  constructor
  · intro h
    exact ⟨_,r.mem_classes y,h,r.refl' y⟩
  · rintro ⟨s,hs,hx,hy⟩
    obtain ⟨z,rfl⟩ := hs
    exact r.trans' hx (r.symm' hy)

/-- 把函数纤维读成块 -/
theorem functionFiber {α β : Type*} (f : α → β) (x y : α) : Setoid.ker f x y ↔ x ∈ f ⁻¹' {f y} := by
  rfl

/-- 后处理使划分变粗 -/
theorem coarsenObservation {α β γ : Type*} (f : α → β) (g : β → γ) : Setoid.ker f ≤ Setoid.ker (g ∘ f) := by
  intro x y h
  change g (f x) = g (f y)
  change f x = f y at h
  rw [h]

/-- 挑战：从同一组块恢复关系 -/
theorem recoverRelation {α : Type*} (r s : Setoid α) (h : r.classes = s.classes) (x y : α) : r x y ↔ s x y := by
  have eq : r=s := Setoid.classes_inj.mpr h
  rw [eq]

/-- 挑战：在商集上唯一定义函数 -/
theorem quotientFactor {α β : Type*} (r : Setoid α) (f : α → β) (h : ∀ x y, r x y → f x=f y) : ∃! g : Quotient r → β, ∀ x, g (Quotient.mk r x)=f x := by
  let descend : Quotient r → β := Quotient.lift f (fun x y xy => h x y xy)
  refine ⟨descend,fun _ => rfl,?_⟩
  intro g hg
  exact funext (fun q => Quotient.inductionOn q (fun x => hg x))

end OdysseyTest.Partitions
