import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

namespace OdysseyTest.Series

/-- 从无穷和读出部分和极限 -/
theorem partialSums (f : ℕ → ℝ) (s : ℝ) (h : HasSum f s) (ε : ℝ) (he : 0 < ε) : ∀ᶠ N in atTop, dist (∑ i ∈ Finset.range N, f i) s < ε := by
  have limit := h.tendsto_sum_nat
  apply (Metric.tendsto_nhds.mp limit)
  exact he

/-- 如何确定一个无穷和 -/
theorem identifySum (f : ℕ → ℝ) (s t : ℝ) (hs : HasSum f s) (ht : HasSum f t) : s=t := by
  exact hs.tsum_eq.symm.trans ht.tsum_eq

/-- 两条误差序列的线性组合 -/
theorem linearCombination (f g : ℕ → ℝ) (a b u v : ℝ) (hf : HasSum f u) (hg : HasSum g v) : HasSum (fun n => a*f n+b*g n) (a*u+b*v) := by
  have left := hf.mul_left a
  have right := hg.mul_left b
  apply left.add right

/-- 精确拆开前缀与尾和 -/
theorem cutAfter (f : ℕ → ℝ) (h : Summable f) (k : ℕ) : (∑' n, f n) - (∑ i ∈ Finset.range k, f i) = ∑' n, f (n+k) := by
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact (h.sum_add_tsum_nat_add k).symm

/-- 用通项极限证伪 -/
theorem termTest (f : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0) (h : Tendsto f atTop (𝓝 a)) : ¬ Summable f := by
  intro summable
  have zero := summable.tendsto_atTop_zero
  apply ha
  exact tendsto_nhds_unique h zero

/-- 缩放几何级数 -/
theorem geometricScale (a r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) : (∑' n : ℕ, a*r^n) = a*(1-r)⁻¹ := by
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr h1]

/-- 求一个交错级数 -/
theorem alternatingThirds : HasSum (fun n : ℕ => (-(1/3:ℝ))^n) (3/4:ℝ) := by
  have h : ‖(-(1/3:ℝ))‖ < 1 := by norm_num [Real.norm_eq_abs,abs_of_neg]
  have value := hasSum_geometric_of_norm_lt_one h
  norm_num at value ⊢
  exact value

/-- 挑战：给出任意截断位置的精确误差 -/
theorem geometricTail (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) (k : ℕ) : (1-r)⁻¹ - (∑ i ∈ Finset.range k, r^i) = r^k*(1-r)⁻¹ := by
  have scaled := ((hasSum_geometric_of_lt_one hr h1).mul_left (r^k)).tsum_eq
  have split := (summable_geometric_of_lt_one hr h1).sum_add_tsum_nat_add k
  simp_rw [pow_add, mul_comm (r^_) (r^k)] at split
  rw [scaled,tsum_geometric_of_lt_one hr h1] at split
  linarith

/-- 挑战：二分预算的剩余额度 -/
theorem halvingBudget (k : ℕ) : 0 ≤ (2:ℝ)-(∑ i ∈ Finset.range k, (1/2:ℝ)^i) ∧ 2-(∑ i ∈ Finset.range (k+1), (1/2:ℝ)^i) = (2-(∑ i ∈ Finset.range k, (1/2:ℝ)^i))/2 := by
  have tail := geometricTail (1/2) (by norm_num) (by norm_num) k
  norm_num at tail
  constructor
  · rw [tail]
    positivity
  · rw [Finset.sum_range_succ]
    linarith

end OdysseyTest.Series
