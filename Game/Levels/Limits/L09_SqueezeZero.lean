import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas

open scoped Topology

World "Limits"
Level 9
Title "挑战：夹住一个未知数列"
Introduction "只知道 v 的逐项上下界。用收敛的上界控制未知数列，证明它也趋于零。\n\n被夹住的是 v；要为 v 满足收敛定义中的每个正误差。 需要回看相关练习时，可打开[为递减倒数列选阈值](../limits/7)。"

Statement (u v : ℕ → ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 0)) (lower : ∀ n, 0 ≤ v n) (upper : ∀ n, v n ≤ u n) : Filter.Tendsto v Filter.atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε he
  refine ⟨N, ?_⟩
  intro n hn
  have h := hN n hn
  rw [Real.dist_eq, sub_zero] at h ⊢
  rw [abs_of_nonneg (lower n)]
  exact lt_of_le_of_lt (le_trans (upper n) (le_abs_self _)) h

Conclusion "当每一项都是非负数时，一个趋零的上界就能把整个数列夹向零。"

/-- 连接一个非严格上界和一个严格上界。 -/
TheoremDoc lt_of_le_of_lt as "lt_of_le_of_lt" in "极限与级数"

/-- 任意实数不超过自身的绝对值。 -/
TheoremDoc le_abs_self as "le_abs_self" in "极限与级数"
NewTheorem lt_of_le_of_lt le_abs_self
