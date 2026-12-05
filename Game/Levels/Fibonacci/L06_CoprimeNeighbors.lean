import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 6
Title "相邻项的共同因子"
Introduction "任意一个同时整除两项的自然数必须整除一。\n\n相关练习：[把前缀和改写为下一项](../fibonacci/5)。"

Statement (n d : ℕ) (h : d ∣ Nat.fib n) (k : d ∣ Nat.fib (n+1)) : d ∣ 1 := by
  Hint "把两个整除条件变成整除最大公约数。输入 `have g := Nat.dvd_gcd h k`。"
  Hint (hidden := true) "相邻斐波那契数互素。"
  have g := Nat.dvd_gcd h k
  Hint (strict := true) "这一步可用 `Nat.fib_coprime_fib_succ`。相邻斐波那契数互素。输入 `simpa [(Nat.fib_coprime_fib_succ n).gcd_eq_one] using {g}`。"
  simpa [(Nat.fib_coprime_fib_succ n).gcd_eq_one] using g

Conclusion "递推中的欧几里得变换保持相邻项最大公约数。"

/-- 相邻斐波那契数互素。 -/
TheoremDoc Nat.fib_coprime_fib_succ as "Nat.fib_coprime_fib_succ" in "斐波那契"
NewTheorem Nat.fib_coprime_fib_succ
