import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 3
Title "内层指标消失"
Introduction "高塔用两张矩形表记录连续的数据变换：A 有两行三列，B 有三行四列。工程师需要确认它们相乘后某个位置的数值。\n\n乘积 AB 有两行四列。固定外部行 i 与列 k 后，中间下标 j 遍历公共维数 `Fin 3`，将对应位置的乘积求和。"

Statement (A : Matrix (Fin 2) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 4) ℤ) (i : Fin 2) (k : Fin 4) : (A * B) i k = ∑ j : Fin 3, A i j * B j k := by
  Hint "目标右侧正是 A 的第 i 行与 B 的第 k 列的点积。检查 `Matrix.mul_apply` 的签名。"
  Hint (hidden := true) "`exact Matrix.mul_apply`，Lean 可从目标推断行、列与公共维数。"
  exact Matrix.mul_apply

Conclusion "乘积保留左矩阵的行下标与右矩阵的列下标，中间的公共维数通过求和被消去。这也是检查矩阵能否相乘的关键。"

/-- 矩阵乘积的一个坐标是一行与一列逐项乘积之和。 -/
TheoremDoc Matrix.mul_apply as "Matrix.mul_apply" in "矩阵与行列式"
NewTheorem Matrix.mul_apply
