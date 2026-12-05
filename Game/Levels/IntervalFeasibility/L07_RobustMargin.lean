import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 7
Title "同时容忍的最大误差"
Introduction "调度员不只要求船位于区间内，还要求左右各留出至少 r 的余量，以容忍位置扰动。\n\n题面的两个不等式表示两份余量都必须放进同一段区间。先消去中心 x，再从总长度条件重建一个满足要求的中心。"

Statement (a b r : ℝ) : (∃ x : ℝ, a+r≤x ∧ x+r≤b) ↔ 2*r≤b-a := by
  Hint "正向将两条不等式结合，消去 x。"
  Hint (hidden := true) "反向选择中点 `(a+b)/2`，用 `linarith` 验证两个余量条件。"
  constructor
  · rintro ⟨x,h,k⟩
    linarith
  · intro budget
    exact ⟨(a+b)/2,by linarith,by linarith⟩

Conclusion "对称余量的可行条件是 2r≤b−a。这里 r 是任意实数；当它用作实际误差半径时，通常还会要求 r≥0。"
