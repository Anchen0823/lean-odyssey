import OdysseyProbability.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Odyssey

namespace OdysseyTest.Covariance

/-- 中心化后的平均值 -/
theorem centeredMean {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : P.mean (fun i => X i-P.mean X)=0 := by
  change (∑ i, P.weight i*(X i-P.mean X))=0
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]
  exact sub_self _

/-- 交换两个收益 -/
theorem covarianceSymmetry {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.cov Y X := by
  change (∑ i, P.weight i*((X i-P.mean X)*(Y i-P.mean Y))) = _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- 自己与自己的协方差 -/
theorem covarianceDiagonal {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) : P.cov X X = P.variance X := by
  unfold FiniteLaw.cov FiniteLaw.variance
  congr 1
  funext i
  ring

/-- 常量不与变量共同波动 -/
theorem constantCovariance {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) : P.cov X (fun _ => c)=0 := by
  unfold FiniteLaw.cov
  rw [FiniteLaw.mean_const]
  simp [FiniteLaw.mean]

/-- 把协方差写成乘积矩 -/
theorem productMoment {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.cov X Y = P.mean (fun i => X i*Y i) - P.mean X * P.mean Y := by
  let μ := P.mean X
  let ν := P.mean Y
  have split : P.cov X Y = ∑ i, (P.weight i*(X i*Y i) + P.weight i*(μ*ν) - (P.weight i*Y i)*μ - (P.weight i*X i)*ν) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp [μ,ν]
    ring
  rw [split]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, P.total, one_mul]
  change P.mean (fun i => X i*Y i) + μ*ν - ν*μ - μ*ν = P.mean (fun i => X i*Y i) - μ*ν
  ring

/-- 把一笔收益拆成两部分 -/
theorem covarianceAdd {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y Z : Ω → ℝ) : P.cov (fun i => X i+Y i) Z = P.cov X Z+P.cov Y Z := by
  rw [productMoment,productMoment,productMoment,FiniteLaw.mean_add]
  simp only [add_mul, FiniteLaw.mean_add]
  ring

/-- 两个收益相加后的方差 -/
theorem varianceOfSum {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : P.variance (fun i => X i+Y i) = P.variance X+P.variance Y+2*P.cov X Y := by
  have point : (fun i => ((X i+Y i)-(P.mean X+P.mean Y))^2) =
      (fun i => ((X i-P.mean X)^2+(Y i-P.mean Y)^2) + ((X i-P.mean X)*(Y i-P.mean Y))*2) := by
    funext i
    ring
  unfold FiniteLaw.variance FiniteLaw.cov
  rw [FiniteLaw.mean_add P X Y, point]
  simp only [FiniteLaw.mean_add, FiniteLaw.mean_mul_const]
  ring

/-- 挑战：同一偏币上的两个收益 -/
theorem twoPointCovariance (p u v a b : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : (FiniteLaw.twoPoint p hp h1).cov (fun i => if i=0 then u else v) (fun i => if i=0 then a else b) = p*(1-p)*(u-v)*(a-b) := by
  rw [productMoment]
  simp [FiniteLaw.mean,FiniteLaw.twoPoint,Fin.sum_univ_two]
  ring

/-- 挑战：协方差的平方上界 -/
theorem covarianceBound {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) (X Y : Ω → ℝ) : (P.cov X Y)^2 ≤ P.variance X * P.variance Y := by
  let μ := P.mean X
  let ν := P.mean Y
  let a := fun i => P.weight i*(X i-μ)^2
  let b := fun i => P.weight i*(Y i-ν)^2
  let z := fun i => P.weight i*((X i-μ)*(Y i-ν))
  have bound (i : Ω) : (z i)^2 ≤ a i*b i := by dsimp [z,a,b]; apply le_of_eq; ring
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (f := a) (g := b) (r := z)
    (fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _))
    (fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _)) (fun i _ => bound i)

end OdysseyTest.Covariance
