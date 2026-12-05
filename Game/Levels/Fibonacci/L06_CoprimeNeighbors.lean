import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 6
Title "相邻项的共同因子"
Introduction "矿洞接收计数器生成的相邻两个斐波那契数，想核验它们的公因数。已知 d 同时整除这两项。\n\n回想欧几里得算法：相邻项的递推相当于加上前一项，所以能够保持最大公约数。库中已证明任意两项相邻斐波那契数互素。"

Statement (n d : ℕ) (h : d ∣ Nat.fib n) (k : d ∣ Nat.fib (n+1)) : d ∣ 1 := by
  Hint "由 `Nat.dvd_gcd h k` 得到 d 整除相邻两项的最大公约数。"
  Hint (hidden := true) "取 `have g := Nat.dvd_gcd h k`，再用 `simpa [(Nat.fib_coprime_fib_succ n).gcd_eq_one] using g`。"
  have g := Nat.dvd_gcd h k
  simpa [(Nat.fib_coprime_fib_succ n).gcd_eq_one] using g

Conclusion "公因数 d 必须整除 1。斐波那契递推不仅控制数值增长，也携带了稳定的整除结构。"

/-- 相邻斐波那契数互素。 -/
TheoremDoc Nat.fib_coprime_fib_succ as "Nat.fib_coprime_fib_succ" in "斐波那契"
NewTheorem Nat.fib_coprime_fib_succ
