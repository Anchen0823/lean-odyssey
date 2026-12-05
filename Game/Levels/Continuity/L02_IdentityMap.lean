import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 2
Title "恒等函数沿用误差半径"
Introduction "从定义构造恒等函数的 δ，确认严格不等号在输入和输出之间如何传递。\n\n相关练习：[从连续性读出输入半径](../continuity/1)。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => x) a := by
  Hint "输入和输出的距离相同，可以选择 δ = ε。输入 `apply Metric.continuousAt_iff.mpr`。"
  Hint (hidden := true) "可写 exact ⟨ε, he, fun _ hx => hx⟩。"
  apply Metric.continuousAt_iff.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{ε}, {he}, fun _ hx => hx⟩`。"
  exact ⟨ε, he, fun _ hx => hx⟩

Conclusion "恒等函数保持距离，不会放大输入误差。"

/-- ContinuousAt f a 要求 f 在 a 附近的像可以任意接近 f a。 -/
DefinitionDoc ContinuousAt as "ContinuousAt" in "极限与微积分"
NewDefinition ContinuousAt
