import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 6
Title "预算与模型复杂度"
Introduction "采样表包含 n 个互不重合的节点，为插值多项式的次数给出严格上界。\n\n相关练习：[还原被采样的读数](../interpolation/5)。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (r : ι → F) (n : ℕ) (count : s.card=n) : (interpolate s v r).degree < (n : WithBot ℕ) := by
  Hint "插值次数严格小于不同节点的个数。输入 `rw [← count]`。"
  Hint (hidden := true) "用采样计数等式替换预算 n。"
  rw [← count]
  Hint (strict := true) "从 `degree_interpolate_lt` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact degree_interpolate_lt r distinct`。"
  exact degree_interpolate_lt r distinct

Conclusion "用含底元素的次数表达式时也涵盖没有节点的情形。"

/-- 重建多项式的次数严格小于节点数。 -/
TheoremDoc Lagrange.degree_interpolate_lt as "Lagrange.degree_interpolate_lt" in "插值"
NewTheorem Lagrange.degree_interpolate_lt
