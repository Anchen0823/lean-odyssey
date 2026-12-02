import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Odyssey

namespace OdysseyTest.LeastSquares

/-- 点积与面积的平方和 -/
theorem lagrangeIdentity (x y u v : ℝ) : (x*u+y*v)^2 + (x*v-y*u)^2 = (x^2+y^2)*(u^2+v^2) := by
  ring_nf

/-- 平面上的柯西不等式 -/
theorem planarCauchy (x y u v : ℝ) : (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  have ident : (x^2+y^2)*(u^2+v^2) = (x*u+y*v)^2+(x*v-y*u)^2 := by ring
  rw [ident]
  linarith [sq_nonneg (x*v-y*u)]

/-- 何时达到点积上界 -/
theorem cauchyEquality (x y u v : ℝ) : (x*u+y*v)^2 = (x^2+y^2)*(u^2+v^2) ↔ x*v=y*u := by
  have ident : (x^2+y^2)*(u^2+v^2) = (x*u+y*v)^2+(x*v-y*u)^2 := by ring
  rw [ident]
  constructor
  · intro h
    have z : (x*v-y*u)^2=0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · intro h
    rw [h]
    ring

/-- 给两个排序列配对 -/
theorem orderedPairing (a b u v : ℝ) (hab : a ≤ b) (huv : u ≤ v) : a*v+b*u ≤ a*u+b*v := by
  have gap : a*u+b*v-(a*v+b*u)=(b-a)*(v-u) := by ring
  apply sub_nonneg.mp
  rw [gap]
  exact mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr huv)

/-- 三次观测的平方损失 -/
theorem threeResiduals (x y z μ t : ℝ) (h : x+y+z=3*μ) : (x-t)^2+(y-t)^2+(z-t)^2 = (x-μ)^2+(y-μ)^2+(z-μ)^2+3*(t-μ)^2 := by
  linear_combination (2*(μ-t))*h

/-- 两点模型的平方损失 -/
theorem weightedLoss (p u v t : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).mean (fun i => ((if i=0 then u else v)-t)^2) = p*(1-p)*(u-v)^2+(p*u+(1-p)*v-t)^2 := by
  unfold FiniteLaw.mean
  rw [Fin.sum_univ_two]
  simp [FiniteLaw.twoPoint]
  ring

/-- 哪一种偏币波动最大 -/
theorem largestBernoulliVariance (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : let V := (FiniteLaw.twoPoint p hp h1).variance (fun i => if i=0 then 1 else 0); V ≤ 1/4 ∧ (V = 1/4 ↔ p=1/2) := by
  dsimp only
  simp [FiniteLaw.variance, FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
  constructor
  · nlinarith [sq_nonneg (p-1/2)]
  · constructor
    · intro h
      have z : (p-1/2)^2 = 0 := by nlinarith
      simpa using (sub_eq_zero.mp (sq_eq_zero_iff.mp z))
    · rintro rfl
      norm_num

/-- 挑战：一般有限分布的偏差–方差分解 -/
theorem biasVariance {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.mean (fun i => (X i-c)^2) = P.variance X + (P.mean X-c)^2 := by
  let μ := P.mean X
  have first : (∑ i, P.weight i * X i) = μ := rfl
  have expand (a : ℝ) : P.mean (fun i => (X i-a)^2) = P.mean (fun i => (X i)^2) - 2*a*μ+a^2 := by
    calc
      _ = ∑ i, (P.weight i*(X i)^2 - (P.weight i*X i)*(2*a) + P.weight i*a^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, first, P.total, one_mul]; change _ = (∑ i, P.weight i * (X i)^2) - _ + _; ring
  change _ = P.mean (fun i => (X i-μ)^2) + (μ-c)^2
  rw [expand, expand]
  ring

/-- 挑战：平方损失的唯一最优预测 -/
theorem uniqueBestPredictor {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (m : ℝ) : (∀ t : ℝ, P.mean (fun i => (X i-m)^2) ≤ P.mean (fun i => (X i-t)^2)) ↔ m = P.mean X := by
  constructor
  · intro h
    specialize h (P.mean X)
    simp only [biasVariance, sub_self, zero_pow (by decide : (2:ℕ)≠0), add_zero] at h
    have eq0 : (P.mean X-m)^2=0 := by linarith [sq_nonneg (P.mean X-m)]
    exact Eq.symm (sub_eq_zero.mp (sq_eq_zero_iff.mp eq0))
  · intro hm t
    subst m
    simp only [biasVariance, sub_self, zero_pow (by decide : (2:ℕ)≠0), add_zero]
    linarith [sq_nonneg (P.mean X-t)]

end OdysseyTest.LeastSquares
