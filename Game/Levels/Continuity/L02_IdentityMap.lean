import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 2
Title "恒等函数沿用误差半径"
Introduction "第一台导航仪不对位置作任何变换，输入是多少，输出就是多少。\n\n要从定义证明恒等函数连续，先接收任意正误差 ε，再选择合适的正半径 δ。这里输入距离与输出距离完全相同。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => x) a := by
  Hint "用 `apply Metric.continuousAt_iff.mpr` 展开连续性目标，再引入 ε、he。"
  Hint (hidden := true) "取半径 ε，并直接传递输入距离证明：`exact ⟨ε, he, fun _ hx => hx⟩`。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  exact ⟨ε, he, fun _ hx => hx⟩

Conclusion "恒等函数不会放大误差，因此 δ = ε 就能满足定义。构造连续性证明通常从寻找这样的输入半径开始。"

/-- ContinuousAt f a 要求 f 在 a 附近的像可以任意接近 f a。 -/
DefinitionDoc ContinuousAt as "ContinuousAt" in "极限与微积分"
NewDefinition ContinuousAt
