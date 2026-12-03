import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 2
Title "恒等函数沿用误差半径"
Introduction "从定义构造恒等函数的 δ，确认严格不等号在输入和输出之间如何传递。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => x) a := by
  Hint "输入和输出的距离相同，可以选择 δ = ε。"
  Hint (hidden := true) "可写 exact ⟨ε, he, fun _ hx => hx⟩。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  exact ⟨ε, he, fun _ hx => hx⟩

Conclusion "恒等函数保持距离，不会放大输入误差。"

/-- ContinuousAt f a 要求 f 在 a 附近的像可以任意接近 f a。 -/
DefinitionDoc ContinuousAt as "ContinuousAt" in "极限与微积分"
NewDefinition ContinuousAt
