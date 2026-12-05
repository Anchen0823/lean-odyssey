import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 7
Title "倍增一步得到平方和"
Introduction "通信站要快速计算远处的计数器读数。工程师发现，用两个较小的相邻项就能直接计算下标 2n+1 的项。\n\n`Nat.fib_add` 是更一般的斐波那契加法公式。把其中两个下标都选为 n，观察乘积如何变成平方。"

Statement (n : ℕ) : Nat.fib (2*n+1) = Nat.fib n^2 + Nat.fib (n+1)^2 := by
  Hint "先用 `rw [two_mul]` 将 2*n 写成 n+n。"
  Hint (hidden := true) "尝试 `simpa [pow_two] using Nat.fib_add n n`。"
  rw [two_mul]
  simpa [pow_two] using Nat.fib_add n n

Conclusion "倍增公式用较小的状态计算接近两倍下标的值。它是快速斐波那契算法的数学基础，而不是只能逐项更新的递推。"

/-- 用两对相邻值计算两指标相加再加一的项。 -/
TheoremDoc Nat.fib_add as "Nat.fib_add" in "斐波那契"

/-- 奇数倍增指标的值是相邻两项的平方和。 -/
TheoremDoc Nat.fib_two_mul_add_one as "Nat.fib_two_mul_add_one" in "斐波那契"
NewTheorem Nat.fib_add Nat.fib_two_mul_add_one
