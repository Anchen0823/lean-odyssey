import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 3
Title "闭区间何时有解"
Introduction "消去变量 x，精确刻画闭区间包含至少一个实数的条件。"

Statement (a b : ℝ) : (∃ x : ℝ, a≤x ∧ x≤b) ↔ a≤b := by
  Hint "从存在的点向两端使用不等式传递。"
  Hint (hidden := true) "若两端相等，端点本身仍可作为见证。"
  constructor
  · rintro ⟨x,left,right⟩
    exact le_trans left right
  · intro ordered
    exact ⟨a,le_rfl,ordered⟩

Conclusion "闭端点允许长度为零的可行集合。"

/-- 每个数都小于或等于自身。 -/
TheoremDoc le_rfl as "le_rfl" in "序与不等式"
NewTheorem le_rfl
