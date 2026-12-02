import OdysseyProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

namespace OdysseyTest.Expectation

/-- 常量的期望 -/
theorem meanConstant {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (c : ℝ) : P.mean (fun _ => c) = c := by
  change (∑ x, P.weight x * c) = c
  rw [← Finset.sum_mul, P.total, one_mul]

/-- 指示函数的期望 -/
theorem indicatorMean {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (P : FiniteLaw Ω) (s : Finset Ω) : P.mean (fun x => if x ∈ s then 1 else 0) = P.mass s := by
  unfold FiniteLaw.mean FiniteLaw.mass
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

/-- 两个收益的期望 -/
theorem meanAdd {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.mean (fun x => X x + Y x) = P.mean X + P.mean Y := by
  unfold FiniteLaw.mean
  simp only [mul_add, Finset.sum_add_distrib]

/-- 用统一倍率计价 -/
theorem meanScale {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.mean (fun x => c*X x) = c*P.mean X := by
  unfold FiniteLaw.mean
  rw [Finset.mul_sum]
  simp only [mul_left_comm]

/-- 逐点优势与平均优势 -/
theorem meanOrder {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) (h : ∀ x, X x ≤ Y x) : P.mean X ≤ P.mean Y := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

/-- 计算两种结果的收益 -/
theorem coinPayout (p u v : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).mean (fun i => if i=0 then u else v) = p*u+(1-p)*v := by
  rw [FiniteLaw.mean, Fin.sum_univ_two]
  simp [FiniteLaw.twoPoint]

/-- 方差的符号 -/
theorem varianceNonnegative {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : 0 ≤ P.variance X := by
  unfold FiniteLaw.variance FiniteLaw.mean
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (P.nonneg i) (sq_nonneg _)

/-- 挑战：伯努利变量的方差 -/
theorem bernoulliVariance (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).variance (fun i => if i=0 then 1 else 0) = p*(1-p) := by
  have h : (FiniteLaw.twoPoint p hp h1).mean (fun i => if i=0 then 1 else 0) = p := by simp [FiniteLaw.mean, FiniteLaw.twoPoint]
  unfold FiniteLaw.variance
  rw [h]
  simp [FiniteLaw.mean, FiniteLaw.twoPoint, Fin.sum_univ_two]
  ring

/-- 挑战：用均值约束尾部概率 -/
theorem markovBound {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (s : Finset Ω) (t : ℝ) (hX : ∀ x, 0 ≤ X x) (hs : ∀ x ∈ s, t ≤ X x) : t * P.mass s ≤ P.mean X := by
  have inside := Finset.sum_le_sum (s := s) (fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (P.nonneg i))
  have outside : (∑ i ∈ s, P.weight i * X i) ≤ P.mean X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (P.nonneg i) (hX i))
  rw [mul_comm, FiniteLaw.mass, Finset.sum_mul]
  exact le_trans inside outside

end OdysseyTest.Expectation
