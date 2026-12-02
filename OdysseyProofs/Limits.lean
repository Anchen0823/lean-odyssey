import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

namespace OdysseyTest.Limits

/-- 给定误差后选择下标 -/
theorem threshold (u : ℕ → ℝ) (a : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ n ≥ N, |u n - a| < ε := by
  simpa only [Real.dist_eq] using (Metric.tendsto_atTop.mp hu ε he)

/-- 常数列从第零项起收敛 -/
theorem constantSeq (a : ℝ) : Filter.Tendsto (fun _ : ℕ => a) Filter.atTop (𝓝 a) := by
  exact tendsto_const_nhds

/-- 有限个例外不影响极限 -/
theorem eventuallyFixed (u : ℕ → ℝ) (a : ℝ) (K : ℕ) (fixed : ∀ n ≥ K, u n = a) : Filter.Tendsto u Filter.atTop (𝓝 a) := by
  apply Filter.Tendsto.congr' (f₁ := fun _ : ℕ => a) _ tendsto_const_nhds
  exact Filter.eventually_atTop.2 ⟨K, fun n hn => (fixed n hn).symm⟩

/-- 删去首项 -/
theorem shiftIndex (u : ℕ → ℝ) (a : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 a) := by
  apply hu.comp
  apply Filter.tendsto_atTop.2
  intro b
  exact Filter.eventually_atTop.2 ⟨b, fun n hn => by change b ≤ n + 1; omega⟩

/-- 极限为正时尾部为正 -/
theorem positiveTail (u : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : ∃ N, ∀ n ≥ N, 0 < u n := by
  exact Filter.eventually_atTop.mp (hu.eventually (lt_mem_nhds ha))

/-- 把误差预算分给两个数列 -/
theorem sumLimit (u v : ℕ → ℝ) (a b : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) (hv : Filter.Tendsto v Filter.atTop (𝓝 b)) : Filter.Tendsto (fun n => u n + v n) Filter.atTop (𝓝 (a + b)) := by
  exact hu.add hv

/-- 为递减倒数列选阈值 -/
theorem reciprocalTail : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- 挑战：一个数列的两个极限 -/
theorem uniqueLimit (u : ℕ → ℝ) (a b : ℝ) (ha : Filter.Tendsto u Filter.atTop (𝓝 a)) (hb : Filter.Tendsto u Filter.atTop (𝓝 b)) : a = b := by
  exact tendsto_nhds_unique ha hb

/-- 挑战：夹住一个未知数列 -/
theorem squeezeZero (u v : ℕ → ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 0)) (lower : ∀ n, 0 ≤ v n) (upper : ∀ n, v n ≤ u n) : Filter.Tendsto v Filter.atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu lower upper

end OdysseyTest.Limits
