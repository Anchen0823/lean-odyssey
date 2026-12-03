import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 3
Title "内层指标消失"
Introduction "确定矩形矩阵相乘后外部指标的类型，以及有限和中内部指标的类型。\n\n相关练习：[逐坐标相加](../matrices/2)、[把逐点加法拆开求和](../bigops/5)。"

Statement (A : Matrix (Fin 2) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 4) ℤ) (i : Fin 2) (k : Fin 4) : (A * B) i k = ∑ j : Fin 3, A i j * B j k := by
  Hint "固定一行一列后，逐个配对中间三个位置。输入 `exact Matrix.mul_apply`。"
  Hint (hidden := true) "Matrix.mul_apply 的中间指标由矩形的公共维数决定。"
  exact Matrix.mul_apply

Conclusion "乘积的行索引来自左矩阵，列索引来自右矩阵。"

/-- 矩阵乘积的一个坐标是一行与一列逐项乘积之和。 -/
TheoremDoc Matrix.mul_apply as "Matrix.mul_apply" in "矩阵与行列式"
NewTheorem Matrix.mul_apply
