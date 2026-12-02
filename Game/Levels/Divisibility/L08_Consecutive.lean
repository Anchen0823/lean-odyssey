import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 8
Title "挑战：相邻整数的公因数"
Introduction "独立刻画任意两个相邻整数的公因数必须整除什么。"

Statement (d a : Int) (h : d ∣ a) (hs : d ∣ a + 1) : d ∣ 1 := by
  have e : (1 : Int) = (a + 1) - a := by ring
  rw [e]
  exact Int.dvd_sub hs h

Conclusion "相邻整数相差一，所以它们的每个公因数都整除一。"
