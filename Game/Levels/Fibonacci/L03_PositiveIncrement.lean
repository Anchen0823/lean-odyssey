import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 3
Title "从正增量得到严格增长"
Introduction "计数器的读数是否会一直严格增加？第一关已经给出了一个相邻项相等的例子。这次记录员补上 n > 0 的条件。\n\n根据递推式，第 n+2 项比第 n+1 项多出第 n 项，因此只需说明这个增量为正。"

Statement (n : ℕ) (hn : 0 < n) : Nat.fib (n+1) < Nat.fib (n+2) := by
  Hint "先用 `rw [Nat.fib_add_two]` 展开后一项，再把目标理解为正增量。"
  Hint (hidden := true) "`have h := Nat.fib_pos.mpr hn` 取得正性证明，然后用 `omega`。"
  rw [Nat.fib_add_two]
  have h := Nat.fib_pos.mpr hn
  omega

Conclusion "当 n > 0 时，斐波那契数 `Nat.fib n` 为正，严格增长随之成立。题面的下标限制恰好避开开头相等的两项。"

/-- 指标严格为正恰好对应数列值严格为正。 -/
TheoremDoc Nat.fib_pos as "Nat.fib_pos" in "斐波那契"

/-- 从下标二开始，每项严格小于后一项。 -/
TheoremDoc Nat.fib_lt_fib_succ as "Nat.fib_lt_fib_succ" in "斐波那契"
NewTheorem Nat.fib_pos Nat.fib_lt_fib_succ
