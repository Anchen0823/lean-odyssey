import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 8
Title "挑战：平方和的望远镜公式"
Introduction "独立证明从零到 n 的各项平方和等于最后两个相邻项的乘积。"

Statement (n : ℕ) : (∑ k ∈ Finset.range (n+1), (Nat.fib k)^2) = Nat.fib n*Nat.fib (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.fib_add_two]
    ring

Conclusion "相邻乘积的增量正好等于新加入的平方。"
