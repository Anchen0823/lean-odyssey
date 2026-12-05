import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 3
Title "平移保持距离"
Introduction "导航仪的坐标原点被移动了 c，但参考点和待测点使用的是同一个新坐标系。\n\n平移后的输出差为 (x + c) - (a + c)，它和原来的输入差相同。因此仍可用输出误差本身作为输入半径。"

Statement (c a : ℝ) : ContinuousAt (fun x : ℝ => x+c) a := by
  Hint "展开连续性定义，选 δ = ε。引入 x 与输入距离界后，比较两个距离表达式。"
  Hint (hidden := true) "用 `simpa [Real.dist_eq] using hx` 消去共同的平移量。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x hx
  simpa [Real.dist_eq] using hx

Conclusion "同时平移两个点保持距离。选择 δ = ε 后，只需通过 `Real.dist_eq` 和化简把输入误差与输出误差联系起来。"
