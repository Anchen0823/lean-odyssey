import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "IntervalFeasibility"
Level 5
Title "把两段预算化成区间"
Introduction "在总预算 T 下，两项的下界分别是 a、b。消去第一项支出，求可行的充要条件。"

Statement (T a b : ℝ) : (∃ x : ℝ, a≤x ∧ b≤T-x) ↔ a+b≤T := by
  Hint "把第二项的下界转成第一项的上界。"
  Hint (hidden := true) "总预算足够时可以先满足某一项的最低要求。"
  constructor
  · rintro ⟨x,h,k⟩
    linarith
  · intro enough
    exact ⟨a,le_rfl,by linarith⟩

Conclusion "变量可以消去，只留下参数之间的限制。"
