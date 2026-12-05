import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 5
Title "转置乘原矩阵"
Introduction "导航塔将实矩阵 A 与自身的转置相乘，形成 Gram 矩阵 AᵀA。测量师希望证明它的行列式不会为负。\n\n本关的 A 是方阵。利用乘积公式和转置不改变行列式的性质，左侧将变为一个实数平方。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : 0 ≤ (A.transpose*A).det := by
  Hint "先 `rw [Matrix.det_mul,Matrix.det_transpose]`，查看目标。"
  Hint (hidden := true) "用 `exact mul_self_nonneg _` 证明平方形式非负。"
  rw [Matrix.det_mul,Matrix.det_transpose]
  exact mul_self_nonneg _

Conclusion "对于实方阵，AᵀA 的行列式等于 det(A) 的平方。因此即使 det(A) 为负，Gram 矩阵的行列式仍然非负。"

/-- 转置保持行列式。 -/
TheoremDoc Matrix.det_transpose as "Matrix.det_transpose" in "矩阵与行列式"

/-- 实数与自身的乘积非负。 -/
TheoremDoc mul_self_nonneg as "mul_self_nonneg" in "矩阵与行列式"
NewTheorem Matrix.det_transpose mul_self_nonneg
