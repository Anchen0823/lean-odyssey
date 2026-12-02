import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 7
Title "倍增一步得到平方和"
Introduction "从加法公式得到奇数下标的倍增公式。"

Statement (n : ℕ) : Nat.fib (2*n+1) = Nat.fib n^2 + Nat.fib (n+1)^2 := by
  Hint "把 2*n 展开为两个相等的下标。"
  Hint (hidden := true) "考虑 Nat.fib_add n n。"
  rw [two_mul]
  simpa [pow_two] using Nat.fib_add n n

Conclusion "倍增允许用两个相邻值跳过一大段逐项递推。"

/-- 用两对相邻值计算两指标相加再加一的项。 -/
TheoremDoc Nat.fib_add as "Nat.fib_add" in "斐波那契"

/-- 奇数倍增指标的值是相邻两项的平方和。 -/
TheoremDoc Nat.fib_two_mul_add_one as "Nat.fib_two_mul_add_one" in "斐波那契"
NewTheorem Nat.fib_add Nat.fib_two_mul_add_one
