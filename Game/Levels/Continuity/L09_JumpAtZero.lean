import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 9
Title "挑战：用任意半径内的点否定连续性"
Introduction "对零点处的阶跃函数，找一个固定输出误差，再为任意正半径构造违反它的输入。\n\n违反连续性的输出误差要固定；接下来应能应对任意正半径。 需要回看相关练习时，可打开[把连续函数应用于收敛数列](../continuity/7)。"

Statement : ¬ ContinuousAt (fun x : ℝ => if x < 0 then (0 : ℝ) else 1) 0 := by
  intro hc
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hc 1 (by norm_num)
  have neg : -δ/2 < 0 := by linarith
  have near : dist (-δ/2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_neg neg]; linarith
  have impossible := h near
  norm_num [neg, Real.dist_eq] at impossible

Conclusion "负半轴上的点可以任意接近零，但函数值始终与零处的值相差一。"

/-- 负数的绝对值等于其相反数。 -/
TheoremDoc abs_of_neg as "abs_of_neg" in "度量与连续性"
NewTheorem abs_of_neg
