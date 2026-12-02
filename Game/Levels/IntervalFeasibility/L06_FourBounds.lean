import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 6
Title "消去一个变量的四条约束"
Introduction "x 有两个下界和两个上界。证明可行性与每个下界都不超过每个上界完全等价。"

Statement (a b u v : ℝ) : (∃ x, (a≤x ∧ b≤x) ∧ x≤u ∧ x≤v) ↔ (a≤u ∧ a≤v) ∧ b≤u ∧ b≤v := by
  Hint "正向连接每对下界与上界。"
  Hint (hidden := true) "反向可选最大下界，也可选最小上界。"
  constructor
  · rintro ⟨x,⟨ha,hb⟩,hu,hv⟩
    exact ⟨⟨le_trans ha hu,le_trans ha hv⟩,le_trans hb hu,le_trans hb hv⟩
  · rintro ⟨⟨au,av⟩,bu,bv⟩
    exact ⟨max a b,⟨le_max_left _ _,le_max_right _ _⟩,max_le au bu,max_le av bv⟩

Conclusion "从上下界交叉配对可以消去变量，同时保留可恢复解的见证。"

/-- 两项共享的上界也是最大值的上界。 -/
TheoremDoc max_le as "max_le" in "区间约束与可行解"
NewTheorem max_le
