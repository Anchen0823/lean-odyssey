import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 4
Title "手算右上角的两个乘积"
Introduction "展开二阶矩阵乘积右上角的有限和，核对每项的行列顺序。\n\n相关练习：[内层指标消失](../matrices/3)。"

Statement (A B : Matrix (Fin 2) (Fin 2) ℤ) : (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  Hint "对 Fin 2 的求和只含下标 0 和 1。输入 `rw [Matrix.mul_apply, Fin.sum_univ_two]`。"
  Hint (hidden := true) "用 Fin.sum_univ_two 将有限和展开为两项。"
  rw [Matrix.mul_apply, Fin.sum_univ_two]

Conclusion "右上角来自第一行与第二列的点积。"

/-- 对 Fin 2 的求和展开为在 0 和 1 处的两项。 -/
TheoremDoc Fin.sum_univ_two as "Fin.sum_univ_two" in "矩阵与行列式"
NewTheorem Fin.sum_univ_two
