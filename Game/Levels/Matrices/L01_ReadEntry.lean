import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 1
Title "先行后列"
Introduction "高塔的维修图纸用两行三列的矩阵记录数据，工程师把图纸转置后，需要核对原来第 i 行第 j 列的位置。\n\n`Matrix (Fin 2) (Fin 3) ℤ` 表示整数矩阵。`Fin 2` 的下标是 0、1，`Fin 3` 的下标是 0、1、2。矩阵可视为接收行、列两个下标的函数，转置将二者交换。"

Statement (A : Matrix (Fin 2) (Fin 3) ℤ) (i : Fin 2) (j : Fin 3) : A.transpose j i = A i j := by
  Hint "转置后，原来的列下标成为行下标。展开 `A.transpose j i`。"
  Hint (hidden := true) "左右两边按定义相同，使用 `rfl`。"
  rfl

Conclusion "在 Lean 中，矩形矩阵的行列下标有不同类型。类型检查能够提前发现很多行列顺序错误。"

/-- Matrix m n R 是以 m 为行指标、n 为列指标、R 为元素类型的矩阵。 -/
DefinitionDoc Matrix as "Matrix" in "线性代数与矩阵"
/-- Fin n 表示小于 n 的自然数，可作一个维度的坐标下标。 -/
DefinitionDoc Fin as "Fin（有限下标）" in "线性代数与矩阵"
NewDefinition Matrix Fin
