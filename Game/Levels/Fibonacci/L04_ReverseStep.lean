import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 4
Title "由后一对恢复前项"
Introduction "档案员只保存了更新后的相邻两项，希望恢复更新之前的第 n 项。\n\n自然数减法在结果本应为负时会截断为零，所以不能随意像整数那样移项。本关要验证被减数正好是两个自然数之和，减去其中一项不会丢失信息。"

Statement (n : ℕ) : Nat.fib (n+2) - Nat.fib (n+1) = Nat.fib n := by
  Hint "展开 `Nat.fib (n+2)`，观察被减去的那一项是否已经包含在和中。"
  Hint (hidden := true) "用 `rw [Nat.fib_add_two]` 后，`omega` 可完成自然数算术。"
  rw [Nat.fib_add_two]
  omega

Conclusion "用后一项减去前一项即可恢复更早的一项。正向更新所需的两项状态，在这一递推中也支持反向恢复。"

/-- 两个相邻项的差可恢复其前一项。 -/
TheoremDoc Nat.fib_add_two_sub_fib_add_one as "Nat.fib_add_two_sub_fib_add_one" in "斐波那契"
NewTheorem Nat.fib_add_two_sub_fib_add_one
