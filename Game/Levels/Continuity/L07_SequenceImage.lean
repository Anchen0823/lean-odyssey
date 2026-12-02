import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 7
Title "把连续函数应用于收敛数列"
Introduction "用一个正半径连接函数的 ε–δ 定义和数列的 ε–N 定义。"

Statement (f : ℝ → ℝ) (u : ℕ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f a)) := by
  Hint "函数先提供输入半径，数列再提供从何时落入这一半径。"
  Hint (hidden := true) "给 hu 的精度是先从 hf 取出的 δ。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨δ, hd, near⟩ := Metric.continuousAt_iff.mp hf ε he
  Hint "数列项只要离 a 小于 {δ} 就够了。用这条半径要求选择尾部下标。"
  obtain ⟨N, tail⟩ := Metric.tendsto_atTop.mp hu δ hd
  exact ⟨N, fun n hn => near (tail n hn)⟩

Conclusion "数列极限与连续性现在共享同一个中间误差界。"
