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
Introduction "平方矩阵的 Gram 矩阵是转置乘原矩阵，证明其行列式非负。\n\n相关练习：[重复行会使复合变换退化](../determinants/4)。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : 0 ≤ (A.transpose*A).det := by
  Hint "用转置保持行列式和乘积公式。输入 `rw [Matrix.det_mul,Matrix.det_transpose]`。"
  Hint (hidden := true) "最后得到的是相同实数的乘积。"
  rw [Matrix.det_mul,Matrix.det_transpose]
  Hint (strict := true) "这一步可用 `mul_self_nonneg`。实数与自身的乘积非负。输入 `exact mul_self_nonneg _`。"
  exact mul_self_nonneg _

Conclusion "平方结构解释了这个非负性结论。"

/-- 转置保持行列式。 -/
TheoremDoc Matrix.det_transpose as "Matrix.det_transpose" in "矩阵与行列式"

/-- 实数与自身的乘积非负。 -/
TheoremDoc mul_self_nonneg as "mul_self_nonneg" in "矩阵与行列式"
NewTheorem Matrix.det_transpose mul_self_nonneg
