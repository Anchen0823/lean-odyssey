import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 9
Title "挑战：用任意半径内的点否定连续性"
Introduction "最后一台设备在输入为负时报告 0，在输入为非负时报告 1。工程师认为它在零点有一次突变，但需要用严格的连续性定义证明。\n\n这是独立反例挑战。目标是 `¬ ContinuousAt ... 0`，请构造能够否定连续性要求的证据。"

Statement : ¬ ContinuousAt (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) 0 := by
  intro hc
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hc 1 (by norm_num)
  have neg : -δ/2 < 0 := by linarith
  have near : dist (-δ/2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_neg neg]; linarith
  have impossible := h near
  norm_num [neg, Real.dist_eq] at impossible

Conclusion "负半轴上的点可以任意接近零，而输出与零点输出的距离始终为 1。连续性的否定需要排除所有可能的正半径，而不是仅找到一个不够小的半径。"

/-- 负数的绝对值等于其相反数。 -/
TheoremDoc abs_of_neg as "abs_of_neg" in "度量与连续性"
NewTheorem abs_of_neg
