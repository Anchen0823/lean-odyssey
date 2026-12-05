import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 2
Title "把递推写成一对状态"
Introduction "知道连续两项时，一步更新这对状态。\n\n相关练习：[相邻两项并非总是严格增加](../fibonacci/1)。"

Statement (n : ℕ) : (Nat.fib (n+1), Nat.fib (n+2)) = (Nat.fib (n+1), Nat.fib n + Nat.fib (n+1)) := by
  Hint "左坐标已经相同，只需计算右坐标。输入 `rw [Nat.fib_add_two]`。"
  Hint (hidden := true) "使用 Nat.fib_add_two。"
  rw [Nat.fib_add_two]

Conclusion "两项状态足以决定其后的全部项。"

/-- 用前两个相邻项表达下标 n+2 的项。 -/
TheoremDoc Nat.fib_add_two as "Nat.fib_add_two" in "斐波那契"
NewTheorem Nat.fib_add_two
