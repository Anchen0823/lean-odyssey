import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 5
Title "把前缀和改写为下一项"
Introduction "档案员要计算计数器从第 0 项到第 n 项的累计读数，却不想逐项累加。`Finset.range (n+1)` 恰好包含这些下标。\n\n库中已有一个把前缀和加一写成斐波那契数的定理。先取得这个等式，再处理自然数减法。"

Statement (n : ℕ) : (∑ k ∈ Finset.range (n+1), Nat.fib k) = Nat.fib (n+2)-1 := by
  Hint "查看 `Nat.fib_succ_eq_succ_sum (n+1)`，它给出了哪一个项与和加一的等式？"
  Hint (hidden := true) "用 `have h : Nat.fib (n+2) = (∑ k ∈ Finset.range (n+1), Nat.fib k)+1 := Nat.fib_succ_eq_succ_sum (n+1)`，再用 `omega`。"
  have h : Nat.fib (n+2) = (∑ k ∈ Finset.range (n+1), Nat.fib k)+1 := Nat.fib_succ_eq_succ_sum (n+1)
  omega

Conclusion "前缀和等于第 n+2 项减一。这个等式说明递推序列的单个后续状态，有时就编码了此前所有读数的总量。"

/-- 较远的一项是此前缀和加一。 -/
TheoremDoc Nat.fib_succ_eq_succ_sum as "Nat.fib_succ_eq_succ_sum" in "斐波那契"
NewTheorem Nat.fib_succ_eq_succ_sum
