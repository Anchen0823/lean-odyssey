import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

namespace OdysseyTest.Interpolation

/-- 设计两点开关 -/
theorem unitAtNode {F : Type*} [Field F] (x y : F) (h : x ≠ y) : (basisDivisor x y).eval x=1 ∧ (basisDivisor x y).eval y=0 := by
  constructor
  · apply eval_basisDivisor_left_of_ne h
  · exact eval_basisDivisor_right

/-- 有限表上的选择函数 -/
theorem deltaBasis {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (i j : ι) (hi : i ∈ s) (hj : j ∈ s) : (Lagrange.basis s v i).eval (v j)=(if j=i then 1 else 0) := by
  split_ifs with eqn
  · subst j
    exact eval_basis_self distinct hi
  · exact eval_basis_of_ne (Ne.symm eqn) hj

/-- 一个样本的重建 -/
theorem oneObservation {F ι : Type*} [Field F] [DecidableEq ι] (v r : ι → F) (i : ι) (x : F) : (interpolate {i} v r).eval x=r i := by
  simp

/-- 先合并样本或先插值 -/
theorem combineSamples {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r t : ι → F) (a : F) : interpolate s v (a • r + t)=a • interpolate s v r + interpolate s v t := by
  calc
    _ = interpolate s v (a • r) + interpolate s v t := (interpolate s v).map_add _ _
    _ = _ := by rw [map_smul]

/-- 还原被采样的读数 -/
theorem readBack {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (r : ι → F) (i : ι) (hi : i ∈ s) (a : F) (h : r i=a) : (interpolate s v r).eval (v i)=a := by
  exact (eval_interpolate_at_node r distinct hi).trans h

/-- 预算与模型复杂度 -/
theorem degreeBudget {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (r : ι → F) (n : ℕ) (count : s.card=n) : (interpolate s v r).degree < (n : WithBot ℕ) := by
  simpa [count] using degree_interpolate_lt r distinct

/-- 未采样位置的扰动 -/
theorem unobservedRows {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r t : ι → F) (same : ∀ i ∈ s, r i=t i) : interpolate s v r=interpolate s v t := by
  apply interpolate_eq_of_values_eq_on
  intro i hi
  exact same i hi

/-- 挑战：给出存在且唯一的重建 -/
theorem uniqueReconstruction {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r : ι → F) (distinct : Set.InjOn v s) : ∃! p : F[X], p.degree < (s.card : WithBot ℕ) ∧ ∀ i ∈ s, p.eval (v i)=r i := by
  refine ⟨interpolate s v r,?_,?_⟩
  · exact ⟨degree_interpolate_lt r distinct,fun i hi => eval_interpolate_at_node r distinct hi⟩
  · intro p hp
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s distinct hp.1 (degree_interpolate_lt r distinct)
    intro i hi
    rw [hp.2 i hi,eval_interpolate_at_node r distinct hi]

/-- 挑战：缺少次数限制会失去唯一性 -/
theorem insufficientSamples : ∃ p q : ℤ[X], p ≠ q ∧ p.eval 0=0 ∧ q.eval 0=0 := by
  refine ⟨0,X,Ne.symm Polynomial.X_ne_zero,?_,?_⟩
  · simp
  · exact Polynomial.eval_X

end OdysseyTest.Interpolation
