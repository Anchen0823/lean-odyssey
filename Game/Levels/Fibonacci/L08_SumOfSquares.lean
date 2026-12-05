import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 8
Title "挑战：平方和的望远镜公式"
Introduction "计数器的维修记录还包含每项读数的平方。工程师提出一个新的累计公式，希望你独立核验。\n\n这是挑战关。请证明从 0 到 n 的斐波那契数平方和等于第 n 项与第 n+1 项的乘积。"

Statement (n : ℕ) : (∑ k ∈ Finset.range (n+1), (Nat.fib k)^2) = Nat.fib n*Nat.fib (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two]
    ring

Conclusion "相邻乘积在每一步的增长量恰好等于新增的平方项，因此通过归纳可以将所有增量累积起来。"
