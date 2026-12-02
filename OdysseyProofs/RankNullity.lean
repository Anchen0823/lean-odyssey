import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Module LinearMap

namespace OdysseyTest.RankNullity

/-- 从核维数恢复秩 -/
theorem dimensionBalance {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) (hv : finrank K V=7) (hk : finrank K (ker f)=2) : finrank K (range f)=5 := by
  have count := f.finrank_range_add_finrank_ker
  rw [hv,hk] at count
  omega

/-- 像不能大于输入空间 -/
theorem rankAtMostDomain {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) : finrank K (range f) ≤ finrank K V := by
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.le_add_right _ _

/-- 从满射恢复完整输出维数 -/
theorem fullImage {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : Function.Surjective f) : finrank K (range f)=finrank K W := by
  have allImage := LinearMap.range_eq_top.mpr h
  rw [allImage,finrank_top]

/-- 核维数为零保证可辨识 -/
theorem nullityZero {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) (h : finrank K (ker f)=0) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp h

/-- 从输出容量得到核的下界 -/
theorem rankDeficit {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) : finrank K V - finrank K W ≤ finrank K (ker f) := by
  have cap := (range f).finrank_le
  rw [← f.finrank_range_add_finrank_ker]
  omega

/-- 等维时由唯一解推到存在解 -/
theorem equalDimension {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (eqdim : finrank K V=finrank K W) (h : Function.Injective f) (y : W) : ∃ x, f x=y := by
  have onto : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).1 h
  obtain ⟨x,hx⟩ := onto y
  exact ⟨x,hx⟩

/-- 压缩产生不可见方向 -/
theorem invisibleVector {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) : ∃ v : V, v ≠ 0 ∧ f v=0 := by
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=f) h)
  exact ⟨v,nz,LinearMap.mem_ker.mp hv⟩

/-- 挑战：每个输入都有不可区分的伙伴 -/
theorem everyInputAmbiguous {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) (x : V) : ∃ z : V, z ≠ x ∧ f z=f x := by
  obtain ⟨v,nz,hv⟩ := invisibleVector f h
  refine ⟨v+x,?_,?_⟩
  · intro eqn
    apply nz
    exact add_right_cancel (eqn.trans (zero_add x).symm)
  · rw [map_add,hv,zero_add]

/-- 挑战：排除任意无损解码器 -/
theorem decoderObstruction {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) (h : finrank K W < finrank K V) : ¬ ∃ decode : W → V, Function.LeftInverse decode f := by
  intro candidate
  obtain ⟨decode,left⟩ := candidate
  obtain ⟨z,nz,same⟩ := everyInputAmbiguous f h 0
  exact nz (left.injective same)

end OdysseyTest.RankNullity
