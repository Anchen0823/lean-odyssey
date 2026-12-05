import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 1
Title "先行后列"
Introduction "读出一个二行三列矩阵转置以后第 j 行第 i 列的值。\n\n相关练习：[从零核推出单射](../linearmaps/7)。"

Statement (A : Matrix (Fin 2) (Fin 3) ℤ) (i : Fin 2) (j : Fin 3) : A.transpose j i = A i j := by
  Hint "将矩阵看作带有两个下标的函数，转置交换参数。输入 `rfl`。"
  Hint (hidden := true) "Matrix.transpose 的定义按相反顺序读取两个指标。"
  rfl

Conclusion "矩形矩阵的行列指标类型不同，可以帮助发现下标错误。"

/-- Matrix m n R 是以 m 为行指标、n 为列指标、R 为元素类型的矩阵。 -/
DefinitionDoc Matrix as "Matrix" in "线性代数与矩阵"
/-- Fin n 表示小于 n 的自然数，可作一个维度的坐标下标。 -/
DefinitionDoc Fin as "Fin（有限下标）" in "线性代数与矩阵"
NewDefinition Matrix Fin
