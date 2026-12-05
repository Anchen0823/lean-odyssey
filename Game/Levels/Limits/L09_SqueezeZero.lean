import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas

open scoped Topology

World "Limits"
Level 9
Title "挑战：夹住一个未知数列"
Introduction "绘图师无法直接读取一座灯塔的信号 v，但传感器保证每次读数非负，且不超过另一列已知趋零的信号 u。\n\n这是本世界的独立挑战。仅使用题面给出的逐项上下界与收敛条件，证明 v 也趋于零。"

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

Conclusion "非负的 v 被夹在 0 与趋零的 u 之间，因此可以继承 u 的尾部误差界。夹逼定理说明，有时不需要知道数列的具体公式也能证明收敛。"

/-- 连接一个非严格上界和一个严格上界。 -/
TheoremDoc lt_of_le_of_lt as "lt_of_le_of_lt" in "极限与级数"

/-- 任意实数不超过自身的绝对值。 -/
TheoremDoc le_abs_self as "le_abs_self" in "极限与级数"
NewTheorem lt_of_le_of_lt le_abs_self
