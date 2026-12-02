import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 4
Title "删去首项"
Introduction "复用原数列的误差阈值，证明向后移动一项保持收敛。"

Statement (u : ℕ → ℝ) (a : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 a) := by
  Hint "当 n ≥ N 时，n + 1 ≥ N 仍成立。"
  Hint (hidden := true) "用 hN (n + 1) 取得界，omega 可以补出下标关系。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε he
  exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩

Conclusion "同一个阈值足以控制右移后的尾部。"
