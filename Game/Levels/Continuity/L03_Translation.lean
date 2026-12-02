import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 3
Title "平移保持距离"
Introduction "把平移前后的两个差化简为同一实数，沿用同一个输入半径。"

Statement (c a : ℝ) : ContinuousAt (fun x : ℝ => x+c) a := by
  Hint "在输出差中消去共同的平移量 c。"
  Hint (hidden := true) "用 Real.dist_eq 展开距离，simp 可消去两个加上的 c。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x hx
  simpa [Real.dist_eq] using hx

Conclusion "同时平移两个点不会改变它们的距离。"
