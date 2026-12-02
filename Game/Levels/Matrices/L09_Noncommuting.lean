import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 9
Title "挑战：两次变换不能换序"
Introduction "找出一个坐标，区分先做 A 再做 B 与先做 B 再做 A 的结果。"

Statement : let A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]; let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]; A * B ≠ B * A := by
  intro h
  have bad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at bad

Conclusion "左上角一个坐标的差异足以否定两个矩阵相等。"
