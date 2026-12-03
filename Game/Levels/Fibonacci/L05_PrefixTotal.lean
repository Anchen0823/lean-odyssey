import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 5
Title "把前缀和改写为下一项"
Introduction "将前 n+1 项的总和写成一个较远的数列项减一。\n\n相关练习：[由后一对恢复前项](../fibonacci/4)。"

Statement (n : ℕ) : (∑ k ∈ Finset.range (n+1), Nat.fib k) = Nat.fib (n+2)-1 := by
  Hint "把累加式移项时记住这是自然数减法。"
  Hint (hidden := true) "读取 Nat.fib_succ_eq_succ_sum (n+1)。 输入 `have h : Nat.fib (n+2) = (∑ k ∈ Finset.range (n+1), Nat.fib k)+1 := Nat.fib_succ_eq_succ_sum (n+1)`。"
  have h : Nat.fib (n+2) = (∑ k ∈ Finset.range (n+1), Nat.fib k)+1 := Nat.fib_succ_eq_succ_sum (n+1)
  Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
  omega

Conclusion "一个数列项记录了整个前缀和。"

/-- 较远的一项是此前缀和加一。 -/
TheoremDoc Nat.fib_succ_eq_succ_sum as "Nat.fib_succ_eq_succ_sum" in "斐波那契"
NewTheorem Nat.fib_succ_eq_succ_sum
