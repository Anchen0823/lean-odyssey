import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 4
Title "从和中减去已知倍数"
Introduction "已知和与一个加数都是 d 的倍数，恢复另一个加数。\n\n相关练习：[串起两个商](../divisibility/3)。"

Statement (d a b : Int) (hs : d ∣ a + b) (ha : d ∣ a) : d ∣ b := by
  Hint "把 b 写成 (a + b) - a，使两个已知整除关系同时出现。输入 `have e : b = (a + b) - a := by ring`。"
  Hint (hidden := true) "Int.dvd_sub hs ha 给出 d ∣ (a+b)-a。"
  have e : b = (a + b) - a := by ring
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{e}]`。"
  rw [e]
  Hint (strict := true) "这一步可用 `Int.dvd_sub`。若 d 同时整除两个整数，则 d 也整除它们的差。输入 `exact Int.dvd_sub hs ha`。"
  exact Int.dvd_sub hs ha

Conclusion "在整数中可以用减法剥离一个已知倍数。"

/-- 若 d 同时整除两个整数，则 d 也整除它们的差。 -/
TheoremDoc Int.dvd_sub as "Int.dvd_sub" in "素因数与整除"
NewTheorem Int.dvd_sub
