import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 9
Title "挑战：缺少次数限制会失去唯一性"
Introduction "只对零点采样。构造两个不同的整系数多项式，要求它们都在这个节点取值零。"

Statement : ∃ p q : ℤ[X], p ≠ q ∧ p.eval 0=0 ∧ q.eval 0=0 := by
  exact ⟨X,0,Polynomial.X_ne_zero,Polynomial.eval_X,by simp⟩

Conclusion "单点足以确定常数；一旦允许更高次，多项式即使在采样点取值相同也可能不同。"

/-- 形式不定元多项式不等于零多项式。 -/
TheoremDoc Polynomial.X_ne_zero as "Polynomial.X_ne_zero" in "插值"
NewTheorem Polynomial.X_ne_zero
