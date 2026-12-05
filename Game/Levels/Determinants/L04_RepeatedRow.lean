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
Introduction "两份传感器读数发生了重复，矩阵 A 的第 i 行和第 j 行完全相同，但 i≠j。工程师想知道，即使再与另一矩阵 B 复合，能否恢复原来的体积信息。\n\n重复的两行使 A 的行列式为零，再利用矩阵乘积的行列式公式即可。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) (i j : n) (hij : i ≠ j) (h : A i=A j) : (A*B).det=0 := by
  Hint "由 `Matrix.det_zero_of_row_eq hij h` 得到 A.det=0。"
  Hint (hidden := true) "用 `rw [Matrix.det_mul,Matrix.det_zero_of_row_eq hij h,zero_mul]`。"
  rw [Matrix.det_mul,Matrix.det_zero_of_row_eq hij h,zero_mul]

Conclusion "一旦某个方阵的行列式为零，与其他同阶方阵相乘后的行列式仍为零。后续线性变换无法恢复已经丢失的维度信息。"

/-- 乘积矩阵的行列式等于两个行列式相乘。 -/
TheoremDoc Matrix.det_mul as "Matrix.det_mul" in "矩阵与行列式"

/-- 两条不同指标的行相同时，行列式为零。 -/
TheoremDoc Matrix.det_zero_of_row_eq as "Matrix.det_zero_of_row_eq" in "矩阵与行列式"
NewTheorem Matrix.det_mul Matrix.det_zero_of_row_eq
