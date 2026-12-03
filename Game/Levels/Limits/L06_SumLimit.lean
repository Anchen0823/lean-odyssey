import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 6
Title "把误差预算分给两个数列"
Introduction "分别选择两个阈值，证明从较大的阈值起和数列满足要求。"

Statement (u v : ℕ → ℝ) (a b : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) (hv : Filter.Tendsto v Filter.atTop (𝓝 b)) : Filter.Tendsto (fun n => u n + v n) Filter.atTop (𝓝 (a + b)) := by
  Hint "对两个数列各使用 ε / 2。绝对值三角不等式合并误差。"
  Hint (hidden := true) "le_max_left 和 le_max_right 分别保证两个阈值都已达到。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have half : 0 < ε / 2 := by linarith
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp hu (ε / 2) half
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hv (ε / 2) half
  refine ⟨max A B, ?_⟩
  intro n hn
  have h₁ := hA n (le_trans (le_max_left _ _) hn)
  have h₂ := hB n (le_trans (le_max_right _ _) hn)
  change dist (u n + v n) (a + b) < ε
  rw [Real.dist_eq] at *
  have rearranged : u n + v n - (a + b) = (u n - a) + (v n - b) := by ring
  rw [rearranged]
  linarith [abs_add_le (u n - a) (v n - b)]

Conclusion "max A B 让两个原本独立的估计在同一项上成立。"

/-- max A B 取两个下标中较大的一个。 -/
DefinitionDoc Max.max as "Max.max" in "极限与微积分"
NewDefinition Max.max

/-- 左侧下标不超过两个下标的最大值。 -/
TheoremDoc le_max_left as "le_max_left" in "极限与级数"

/-- 右侧下标不超过两个下标的最大值。 -/
TheoremDoc le_max_right as "le_max_right" in "极限与级数"
NewTheorem le_max_left le_max_right
