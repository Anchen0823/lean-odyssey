import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 4
Title "绝对值函数连续"
Introduction "用绝对值的反三角不等式控制输出变化，包括 a = 0 的情形。"

Statement (a : ℝ) : ContinuousAt (fun x : ℝ => |x|) a := by
  Hint "先将两个方向的距离都写成绝对值，再比较。"
  Hint (hidden := true) "abs_abs_sub_abs_le_abs_sub 给出所需的非严格上界。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx ⊢
  exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub x a) hx

Conclusion "跨越零点时同一个距离估计仍然有效。"
