import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 9
Title "挑战：两次变换不能换序"
Introduction "工程师发现两台装置的执行次序可能影响最终结果。他给出两个具体二阶矩阵，要求你独立核验 AB 与 BA 不相等。\n\n`let A := ...` 与 `let B := ...` 在题面中定义了局部矩阵。这不是一般交换律的证明，而是一个具体反例挑战。"

Statement : let A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]; let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]; A * B ≠ B * A := by
  intro h
  have bad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at bad

Conclusion "两个矩阵只要有一个坐标不同，就不能相等。本题利用左上角的不同构成反例，说明矩阵乘法一般不满足交换律。"
