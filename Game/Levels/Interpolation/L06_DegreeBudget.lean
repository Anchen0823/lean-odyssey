import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 6
Title "预算与模型复杂度"
Introduction "测量站希望重建的公式既符合观测，又不会使用多余的模型自由度。已知一共有 n 个不同节点，需要证明插值多项式的次数严格小于 n。\n\n这里 `.degree` 的类型是 `WithBot ℕ`，因为零多项式的次数用底元素表示。它与此前的 `natDegree` 不完全相同。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (distinct : Set.InjOn v s) (r : ι → F) (n : ℕ) (count : s.card=n) : (interpolate s v r).degree < (n : WithBot ℕ) := by
  Hint "由 count 将 n 换回采样集合 s 的基数。"
  Hint (hidden := true) "`rw [← count]` 后，`exact degree_interpolate_lt r distinct`。"
  rw [← count]
  exact degree_interpolate_lt r distinct

Conclusion "n 个不同节点得到次数小于 n 的插值多项式。使用含底元素的次数类型，也能正确表达空采样产生零多项式的情形。"

/-- 重建多项式的次数严格小于节点数。 -/
TheoremDoc Lagrange.degree_interpolate_lt as "Lagrange.degree_interpolate_lt" in "插值"
NewTheorem Lagrange.degree_interpolate_lt
