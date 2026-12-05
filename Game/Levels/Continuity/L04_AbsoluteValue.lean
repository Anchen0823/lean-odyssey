import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 4
Title "绝对值函数连续"
Introduction "一台只报告读数大小的设备会将负数变为正数。绘图师担心，在零点附近跨越正负两侧时，误差是否会突然变大。\n\n回想绝对值章节的反三角不等式：两个绝对值的差的大小不超过原始距离。这一估计对所有实数都成立，包括跨越零点的情形。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => |x|) a := by
  Hint "展开定义并选 δ = ε，再将输入与输出距离改成绝对值。"
  Hint (hidden := true) "使用 `lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub x a) hx`（hx 为输入误差证明）。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx ⊢
  exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub x a) hx

Conclusion "绝对值函数在每个实数处连续。非严格距离上界与严格输入半径结合，仍能给出严格的输出误差界。"
