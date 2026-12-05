import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 6
Title "把误差预算分给两个数列"
Introduction "两座灯塔分别发出 u、v 的信号，调度员要把它们相加，并证明总信号趋于 a + b。\n\n总误差的预算是 ε。给两座灯塔各分配 ε / 2，分别取得阈值 A、B，再选一个同时超过两者的阈值。最后用三角不等式控制合并后的误差。"

Statement (u v : ℕ → ℝ) (a b : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) (hv : Filter.Tendsto v Filter.atTop (𝓝 b)) : Filter.Tendsto (fun n => u n + v n) Filter.atTop (𝓝 (a + b)) := by
  Hint "先证明 ε / 2 为正，分别对 hu、hv 取出尾部估计。最终见证取 `max A B`。"
  Hint (hidden := true) "用 `le_max_left`、`le_max_right` 与 hn 取得两个估计。将总误差重写为 `(u n - a) + (v n - b)`，再用 `abs_add_le` 与线性算术。"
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

Conclusion "你完成了真正的 ε–N 组合证明。取 max A B 保证两份估计同时适用，分配误差预算则使两份严格误差相加后仍小于 ε。"

/-- max A B 取两个下标中较大的一个。 -/
DefinitionDoc Max.max as "Max.max" in "极限与微积分"
NewDefinition Max.max

/-- 左侧下标不超过两个下标的最大值。 -/
TheoremDoc le_max_left as "le_max_left" in "极限与级数"

/-- 右侧下标不超过两个下标的最大值。 -/
TheoremDoc le_max_right as "le_max_right" in "极限与级数"
NewTheorem le_max_left le_max_right
