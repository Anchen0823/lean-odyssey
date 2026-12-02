import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

namespace OdysseyTest.GroupMaps

/-- 单位元的像 -/
theorem preserveUnit {G H : Type*} [Group G] [Group H] (f : G →* H) : f 1 = 1 := by
  simp

/-- 乘积取逆的次序 -/
theorem reverseProduct {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) : f ((x * y)⁻¹) = (f y)⁻¹ * (f x)⁻¹ := by
  simp only [mul_inv_rev, map_mul, map_inv]

/-- 核的成员条件 -/
theorem readKernel {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) : x ∈ f.ker ↔ f x = 1 := by
  rfl

/-- 核对乘法封闭 -/
theorem kernelProduct {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) (hx : x ∈ f.ker) (hy : y ∈ f.ker) : x * y ∈ f.ker := by
  exact f.ker.mul_mem hx hy

/-- 共轭仍落在核中 -/
theorem kernelConjugate {G H : Type*} [Group G] [Group H] (f : G →* H) (g k : G) (hk : k ∈ f.ker) : g * k * g⁻¹ ∈ f.ker := by
  exact Subgroup.Normal.conj_mem k hk g

/-- 两个输入何时具有相同的像 -/
theorem sameImage {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) : x / y ∈ f.ker ↔ f x = f y := by
  exact f.div_mem_ker_iff

/-- 复合同态的核 -/
theorem compositeKernel {G H K : Type*} [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) (x : G) : x ∈ (g.comp f).ker ↔ f x ∈ g.ker := by
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]

/-- 挑战：平凡核推出单射 -/
theorem detectInjective {G H : Type*} [Group G] [Group H] (f : G →* H) (hker : ∀ k ∈ f.ker, k = 1) : Function.Injective f := by
  apply f.ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro k hk
  simpa only [hker k hk] using (Subgroup.one_mem (⊥ : Subgroup G))

/-- 挑战：求直积投影的核 -/
theorem projectionKernel {G H : Type*} [Group G] [Group H] (p : G × H) : p ∈ (MonoidHom.fst G H).ker ↔ ∃ h : H, p = (1, h) := by
  rcases p with ⟨x, y⟩
  change x = 1 ↔ ∃ h : H, (x, y) = (1, h)
  simp

end OdysseyTest.GroupMaps
