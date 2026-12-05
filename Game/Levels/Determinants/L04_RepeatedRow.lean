import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 4
Title "重复行会使复合变换退化"
Introduction "已知矩阵 A 有两行相同。求先后复合 A、B 所得矩阵的行列式。\n\n相关练习：[分轴缩放的总倍率](../determinants/3)。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) (i j : n) (hij : i ≠ j) (h : A i=A j) : (A*B).det=0 := by
  Hint "重复行先使 A 的行列式为零。输入 `rw [Matrix.det_mul,Matrix.det_zero_of_row_eq hij h,zero_mul]`。"
  Hint (hidden := true) "用乘积公式把这一性质传到复合变换。"
  rw [Matrix.det_mul,Matrix.det_zero_of_row_eq hij h,zero_mul]

Conclusion "后续相乘无法恢复已经丢失的有向体积。"

/-- 乘积矩阵的行列式等于两个行列式相乘。 -/
TheoremDoc Matrix.det_mul as "Matrix.det_mul" in "矩阵与行列式"

/-- 两条不同指标的行相同时，行列式为零。 -/
TheoremDoc Matrix.det_zero_of_row_eq as "Matrix.det_zero_of_row_eq" in "矩阵与行列式"
NewTheorem Matrix.det_mul Matrix.det_zero_of_row_eq
