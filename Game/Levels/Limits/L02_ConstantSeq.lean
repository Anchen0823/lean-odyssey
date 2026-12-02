import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 2
Title "常数列从第零项起收敛"
Introduction "给出一个适用于所有正误差的具体下标。"

Statement (a : ℝ) : Filter.Tendsto (fun _ : ℕ => a) Filter.atTop (𝓝 a) := by
  Hint "写出 ε–N 定义后，任意一项与 a 的距离都为零。"
  Hint (hidden := true) "先用 apply Metric.tendsto_atTop.mpr，然后给出见证 0。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  exact ⟨0, fun _ _ => by simpa using he⟩

Conclusion "对常数列，起始下标可以与误差无关。"
