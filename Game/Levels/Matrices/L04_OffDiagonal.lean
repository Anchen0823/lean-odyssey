import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 4
Title "手算右上角的两个乘积"
Introduction "维修师给你两个二阶矩阵，但这次只需要核对乘积的右上角，不必算出其他三个位置。\n\nLean 的下标从 0 开始，所以右上角是 `(0, 1)`。先按矩阵乘法展开，再把 `Fin 2` 上的求和变成两项。"

Statement (A B : Matrix (Fin 2) (Fin 2) ℤ) : (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  Hint "用 `Matrix.mul_apply` 展开乘积的指定坐标。求和下标只有 0、1 两种。"
  Hint (hidden := true) "输入 `rw [Matrix.mul_apply, Fin.sum_univ_two]`。"
  rw [Matrix.mul_apply, Fin.sum_univ_two]

Conclusion "右上角取自第一行与第二列的点积。通过指定坐标，可以只计算证明真正需要的部分。"

/-- 对 Fin 2 的求和展开为在 0 和 1 处的两项。 -/
TheoremDoc Fin.sum_univ_two as "Fin.sum_univ_two" in "矩阵与行列式"
NewTheorem Fin.sum_univ_two
