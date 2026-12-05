import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 4
Title "用中点解决严格约束"
Introduction "这段水道不能紧贴任何一侧边界，因此需要满足严格条件 a<x<b。调度员还希望位置距离两侧一样远。\n\n已知 a<b，可用实数中点作为候选。给出候选后，需要同时证明两个严格不等式和一条距离等式。"

Statement (a b : ℝ) (h : a<b) : ∃ x, a<x ∧ x<b ∧ x-a=b-x := by
  Hint "比较 a、b 与它们的平均值 `(a+b)/2`。"
  Hint (hidden := true) "`refine ⟨(a+b)/2,?_,?_,?_⟩ <;> linarith`。"
  refine ⟨(a+b)/2,?_,?_,?_⟩ <;> linarith

Conclusion "中点具有正的左右间距，并使两边距离相同。严格约束需要内部点，不能像闭区间那样直接选左端点。"
