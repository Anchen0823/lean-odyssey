import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 4
Title "从和中减去已知倍数"
Introduction "已知和与一个加数都是 d 的倍数，恢复另一个加数。"

Statement (d a b : Int) (hs : d ∣ a + b) (ha : d ∣ a) : d ∣ b := by
  Hint "把 b 写成 (a + b) - a，使两个已知整除关系同时出现。"
  Hint (hidden := true) "Int.dvd_sub hs ha 给出 d ∣ (a+b)-a。"
  have e : b = (a + b) - a := by ring
  rw [e]
  exact Int.dvd_sub hs ha

Conclusion "在整数中可以用减法剥离一个已知倍数。"

/-- 若 d 同时整除两个整数，则 d 也整除它们的差。 -/
TheoremDoc Int.dvd_sub as "Int.dvd_sub" in "素因数与整除"
NewTheorem Int.dvd_sub
