import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 9
Title "挑战：最大余量的中心唯一"
Introduction "当 a≤b 时，证明恰有一个中心能同时在两侧留下半个区间长度的余量，并确定其值。\n\n两端的余量都要达到要求，结论还要排除其他中心。检查退化区间的情形。 需要回看相关练习时，可打开[同时容忍的最大误差](../intervalfeasibility/7)。"

Statement (a b : ℝ) (h : a≤b) : ∃! x : ℝ, a≤x ∧ x≤b ∧ (b-a)/2≤x-a ∧ (b-a)/2≤b-x := by
  refine ⟨(a+b)/2,⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  rintro x ⟨_,_,left,right⟩
  linarith

Conclusion "区间退化成一点时，余量为零，唯一性仍成立。"
