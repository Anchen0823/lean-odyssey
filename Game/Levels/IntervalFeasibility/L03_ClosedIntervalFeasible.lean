import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 3
Title "闭区间何时有解"
Introduction "绘图师确定了水道的左右边界 a、b，调度员想先判断有没有任何合法位置，而不是立即选定位置。\n\n目标左侧是一个存在命题，右侧只比较端点。正向用存在的 x 连接两条不等式；反向则要提供一个具体位置。"

Statement (a b : ℝ) : (∃ x : ℝ, a≤x ∧ x≤b) ↔ a≤b := by
  Hint "正向取出 x 与两个界，用 `le_trans` 连接。"
  Hint (hidden := true) "反向已知 a≤b，可以直接选 a 作为见证，左界由 `le_rfl` 提供。"
  constructor
  · rintro ⟨x,left,right⟩
    exact le_trans left right
  · intro ordered
    exact ⟨a,le_rfl,ordered⟩

Conclusion "闭区间非空恰好意味着左端点不超过右端点。即使两端相等，唯一的端点仍是合法见证。"

/-- 每个数都小于或等于自身。 -/
TheoremDoc le_rfl as "le_rfl" in "序与不等式"
NewTheorem le_rfl
