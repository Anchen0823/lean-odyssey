import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 9
Title "挑战：缺少次数限制会失去唯一性"
Introduction "一位测量师宣称，只要知道多项式在零点的值，就能恢复整个多项式，却没有对次数作任何限制。\n\n这是独立反例挑战。请交出两个不同的整数系数多项式，证明它们在零点处都取值为零。"

Statement : ∃ p q : ℤ[X], p ≠ q ∧ p.eval 0=0 ∧ q.eval 0=0 := by
  exact ⟨X,0,Polynomial.X_ne_zero,Polynomial.eval_X,by simp⟩

Conclusion "X 与零多项式在零点的值相同，却不是同一个多项式。这说明采样一致并不自动保证重建唯一；次数限制为前一关提供了关键的信息预算。"

/-- 形式不定元多项式不等于零多项式。 -/
TheoremDoc Polynomial.X_ne_zero as "Polynomial.X_ne_zero" in "插值"
NewTheorem Polynomial.X_ne_zero
