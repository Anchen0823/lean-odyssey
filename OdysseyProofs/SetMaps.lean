import Mathlib.Data.Set.Image

namespace OdysseyTest.SetMaps

/-- 从输出端读原像 -/
theorem preimage (f : Nat → Int) (t : Set Int) (n : Nat) : n ∈ f ⁻¹' t ↔ f n ∈ t := by
  exact Iff.rfl

/-- 原像保交 -/
theorem preInter (f : Nat → Int) (s t : Set Int) : f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t := by
  exact Set.preimage_inter

/-- 复合的原像 -/
theorem preComp (f : Nat → Int) (g : Int → Nat) (s : Set Nat) : (g ∘ f) ⁻¹' s = f ⁻¹' (g ⁻¹' s) := by
  exact Set.preimage_comp

/-- 给像集成员一个来源 -/
theorem image (f : Nat → Int) (s : Set Nat) (x : Nat) (hx : x ∈ s) : f x ∈ f '' s := by
  exact Set.mem_image_of_mem f hx

/-- 把包含关系移到另一侧 -/
theorem transfer (f : Nat → Int) (s : Set Nat) (t : Set Int) : f '' s ⊆ t ↔ s ⊆ f ⁻¹' t := by
  exact Set.image_subset_iff

/-- 先拉回再送出 -/
theorem backToTarget (f : Nat → Int) (t : Set Int) : f '' (f ⁻¹' t) ⊆ t := by
  exact Set.image_preimage_subset f t

/-- 满射恢复输出集合 -/
theorem surjRestore (f : Nat → Int) (hf : Function.Surjective f) (t : Set Int) : f '' (f ⁻¹' t) = t := by
  exact Set.image_preimage_eq t hf

/-- 单射恢复输入集合 -/
theorem injRestore (f : Nat → Int) (hf : Function.Injective f) (s : Set Nat) : f ⁻¹' (f '' s) = s := by
  exact Set.preimage_image_eq s hf

end OdysseyTest.SetMaps
