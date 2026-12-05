import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 8
Title "挑战：给出存在且唯一的重建"
Introduction "绘图师准备提交正式的航图重建证书。只要给定互不重合的采样节点及每个节点的值，就希望得到一个符合全部观测、且次数受限的多项式。\n\n这是独立综合挑战。请证明这样的多项式存在且唯一，并保留题面中的次数限制。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r : ι → F) (distinct : Set.InjOn v s) : ∃! p : F[X], p.degree < (s.card : WithBot ℕ) ∧ ∀ i ∈ s, p.eval (v i)=r i := by
  refine ⟨interpolate s v r,⟨degree_interpolate_lt r distinct,fun i hi => eval_interpolate_at_node r distinct hi⟩,?_⟩
  intro p hp
  exact eq_interpolate_of_eval_eq r distinct hp.1 hp.2

Conclusion "插值提供实际候选，节点求值与次数界验证候选符合规格；唯一性定理则排除其他同样符合规格的多项式。存在与唯一必须分别证明。"

/-- 符合次数与数据约束的多项式必是插值结果。 -/
TheoremDoc Lagrange.eq_interpolate_of_eval_eq as "Lagrange.eq_interpolate_of_eval_eq" in "插值"

/-- 足够多的不同采样点上取值相同使低次多项式相等。 -/
TheoremDoc Polynomial.eq_of_degrees_lt_of_eval_index_eq as "Polynomial.eq_of_degrees_lt_of_eval_index_eq" in "插值"
NewTheorem Lagrange.eq_interpolate_of_eval_eq Polynomial.eq_of_degrees_lt_of_eval_index_eq
