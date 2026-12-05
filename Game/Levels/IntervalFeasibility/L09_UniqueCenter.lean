import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 9
Title "挑战：最大余量的中心唯一"
Introduction "水道的边界满足 a≤b。调度员准备寻找能够同时保留两侧最大对称余量的中心，并检查这种安排是否唯一。\n\n这是独立挑战。目标是唯一存在命题，要求中心位于区间内，且两侧余量都至少是区间长度的一半。"

Statement (a b : ℝ) (h : a≤b) : ∃! x : ℝ, a≤x ∧ x≤b ∧ (b-a)/2≤x-a ∧ (b-a)/2≤b-x := by
  refine ⟨(a+b)/2,⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  rintro x ⟨_,_,left,right⟩
  linarith

Conclusion "中点达到指定的对称余量，任何其他满足条件的位置都必须同时不小于也不大于它。即使区间退化成一点，唯一性仍然成立。"
