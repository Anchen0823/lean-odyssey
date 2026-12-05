import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 3
Title "从正增量得到严格增长"
Introduction "在明确的起始范围内比较两项，指出增量为什么严格大于零。\n\n相关练习：[把递推写成一对状态](../fibonacci/2)。"

Statement (n : ℕ) (hn : 0 < n) : Nat.fib (n+1) < Nat.fib (n+2) := by
  Hint "差由两步之前的数决定。输入 `rw [Nat.fib_add_two]`。"
  Hint (hidden := true) "取得 Nat.fib_pos.mpr hn 后用 omega。"
  rw [Nat.fib_add_two]
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have h := Nat.fib_pos.mpr hn`。"
  have h := Nat.fib_pos.mpr hn
  Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
  omega

Conclusion "索引的限制排除了开头的一对相等项。"

/-- 指标严格为正恰好对应数列值严格为正。 -/
TheoremDoc Nat.fib_pos as "Nat.fib_pos" in "斐波那契"

/-- 从下标二开始，每项严格小于后一项。 -/
TheoremDoc Nat.fib_lt_fib_succ as "Nat.fib_lt_fib_succ" in "斐波那契"
NewTheorem Nat.fib_pos Nat.fib_lt_fib_succ
