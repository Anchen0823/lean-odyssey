import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 8
Title "挑战：给出存在且唯一的重建"
Introduction "构造符合所有样本且次数小于节点数的多项式，并证明任何符合这些条件的多项式都等于它。\n\n一份合格的插值多项式要满足样本取值和次数界；唯一性只比较同样合格的候选。 需要回看相关练习时，可打开[未采样位置的扰动](../interpolation/7)。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r : ι → F) (distinct : Set.InjOn v s) : ∃! p : F[X], p.degree < (s.card : WithBot ℕ) ∧ ∀ i ∈ s, p.eval (v i)=r i := by
  refine ⟨interpolate s v r,⟨degree_interpolate_lt r distinct,fun i hi => eval_interpolate_at_node r distinct hi⟩,?_⟩
  intro p hp
  exact eq_interpolate_of_eval_eq r distinct hp.1 hp.2

Conclusion "存在性构造了候选多项式，次数和采样条件一起保证唯一性。"

/-- 符合次数与数据约束的多项式必是插值结果。 -/
TheoremDoc Lagrange.eq_interpolate_of_eval_eq as "Lagrange.eq_interpolate_of_eval_eq" in "插值"

/-- 足够多的不同采样点上取值相同使低次多项式相等。 -/
TheoremDoc Polynomial.eq_of_degrees_lt_of_eval_index_eq as "Polynomial.eq_of_degrees_lt_of_eval_index_eq" in "插值"
NewTheorem Lagrange.eq_interpolate_of_eval_eq Polynomial.eq_of_degrees_lt_of_eval_index_eq
