import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 5
Title "极限为正时尾部为正"
Introduction "为正极限选择合适的误差半径，排除尾部的非正项。"

Statement (u : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : ∃ N, ∀ n ≥ N, 0 < u n := by
  Hint "取半径 a / 2，再从绝对值不等式抽取下界。"
  Hint (hidden := true) "用 abs_lt 的左半边得到 -(a/2) < u n - a。"
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (a / 2) (by linarith)
  refine ⟨N, ?_⟩
  intro n hn
  have h := hN n hn
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.1]

Conclusion "极限和零之间的空隙决定了可用的半径。"

/-- 将严格的绝对值上界拆成严格的下界和上界。 -/
TheoremDoc abs_lt as "abs_lt" in "极限与级数"
NewTheorem abs_lt
