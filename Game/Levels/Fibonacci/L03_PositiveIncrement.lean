import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 3
Title "从正增量得到严格增长"
Introduction "在明确的起始范围内比较两项，指出增量为什么严格大于零。"

Statement (n : ℕ) (hn : 0 < n) : Nat.fib (n+1) < Nat.fib (n+2) := by
  Hint "差由两步之前的数决定。"
  Hint (hidden := true) "取得 Nat.fib_pos.mpr hn 后用 omega。"
  rw [Nat.fib_add_two]
  have h := Nat.fib_pos.mpr hn
  omega

Conclusion "索引的限制排除了开头的一对相等项。"

/-- 指标严格为正恰好对应数列值严格为正。 -/
TheoremDoc Nat.fib_pos as "Nat.fib_pos" in "斐波那契"

/-- 从下标二开始，每项严格小于后一项。 -/
TheoremDoc Nat.fib_lt_fib_succ as "Nat.fib_lt_fib_succ" in "斐波那契"
NewTheorem Nat.fib_pos Nat.fib_lt_fib_succ
