import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 7
Title "同时容忍的最大误差"
Introduction "在区间 [a,b] 中选择一个中心，使左右两边都至少保留 r 的余量。消去中心变量。"

Statement (a b r : ℝ) : (∃ x : ℝ, a+r≤x ∧ x+r≤b) ↔ 2*r≤b-a := by
  Hint "要求的两份相同余量要同时装进整个区间。"
  Hint (hidden := true) "用中点可以对称地满足两边。"
  constructor
  · rintro ⟨x,h,k⟩
    linarith
  · intro budget
    exact ⟨(a+b)/2,by linarith,by linarith⟩

Conclusion "这为区间选择的抗扰动能力给出了精确限制。"
