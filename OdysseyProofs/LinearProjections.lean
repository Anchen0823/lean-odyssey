import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

namespace OdysseyTest.LinearProjections

/-- 像中的向量都是不动点 -/
theorem fixImage {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (x : V) (hx : x∈LinearMap.range p) : p x=x := by
  rcases hx with ⟨w,hw⟩
  rw [← hw]
  apply idem

/-- 原向量与观测之差不可见 -/
theorem remainderInvisible {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : v-p v∈LinearMap.ker p := by
  simp [LinearMap.mem_ker,map_sub,idem]

/-- 像与核只能交于零 -/
theorem intersectionZero {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (x : V) (hr : x∈LinearMap.range p) (hk : x∈LinearMap.ker p) : x=0 := by
  obtain ⟨y,rfl⟩ := hr
  change p (p y)=0 at hk
  simpa [idem] using hk

/-- 每个向量可拆成可见和不可见部分 -/
theorem decomposeVector {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : ∃ a b : V, a∈LinearMap.range p ∧ b∈LinearMap.ker p ∧ a+b=v := by
  refine ⟨p v,v-p v,LinearMap.mem_range_self p v,?_,?_⟩
  · change p (v-p v)=0; rw [map_sub,idem,sub_self]
  · abel

/-- 从任意合法分解恢复可见部分 -/
theorem recoverVisible {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v a b : V) (ha : a∈LinearMap.range p) (hb : b∈LinearMap.ker p) (eqn : a+b=v) : p v=a := by
  obtain ⟨x,rfl⟩ := ha
  change p b=0 at hb
  simp [← eqn, map_add,idem,hb]

/-- 互补观测自身也是投影 -/
theorem complementTwice {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : (LinearMap.id-p : V →ₗ[K] V) ((LinearMap.id-p : V →ₗ[K] V) v)=(LinearMap.id-p : V →ₗ[K] V) v := by
  change (v-p v)-p (v-p v)=v-p v
  have hz : p (v-p v)=0 := remainderInvisible p idem v
  rw [hz,sub_zero]

/-- 互补投影的像恰好是原来的核 -/
theorem exchangeKernelImage {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) : LinearMap.range (LinearMap.id-p)=LinearMap.ker p := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,rfl⟩ := hv
    change p (x-p x)=0
    rw [map_sub,idem,sub_self]
  · intro h
    exact ⟨v,show v-p v=v by rw [show p v=0 from h,sub_zero]⟩

/-- 挑战：分解作为有序对唯一 -/
theorem uniqueDecomposition {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (v : V) : ∃! z : V × V, z.1∈LinearMap.range p ∧ z.2∈LinearMap.ker p ∧ z.1+z.2=v := by
  refine ⟨(p v,v-p v),⟨⟨v,rfl⟩,remainderInvisible p idem v,by dsimp; abel⟩,?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,eqn⟩
  obtain rfl : p v=a := recoverVisible p idem v a b ha hb eqn
  apply Prod.ext
  · rfl
  · change b=v-p v
    change p v+b=v at eqn
    exact (eq_sub_iff_add_eq).mpr ((add_comm b (p v)).trans eqn)

/-- 挑战：像和核唯一确定观测算子 -/
theorem determineProjector {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (q : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (idemQ : ∀ v, q (q v)=q v) (image : LinearMap.range p=LinearMap.range q) (kernel : LinearMap.ker p=LinearMap.ker q) : p=q := by
  ext x
  have a : p x∈LinearMap.range q := by rw [← image]; exact ⟨x,rfl⟩
  exact (recoverVisible q idemQ x (p x) (x-p x) a (kernel ▸ remainderInvisible p idem x) (by abel)).symm

end OdysseyTest.LinearProjections
