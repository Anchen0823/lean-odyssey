import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 5
Title "用一行读取向量"
Introduction "工程师现在将矩阵 A 用在一个二维整数向量 v 上。向量在 Lean 中写作 `Fin 2 → ℤ`，也就是由有限下标索引的坐标函数。\n\n`A *ᵥ v` 表示矩阵乘列向量。输出的第 i 个坐标是 A 的第 i 行与 v 的点积；先用定义把它换成有限求和。"

Statement (A : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) (i : Fin 2) : (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 := by
  Hint "试用 `change (∑ j : Fin 2, A i j * v j) = _` 显式写出点积。"
  Hint (hidden := true) "再用 `rw [Fin.sum_univ_two]` 展开两个下标。"
  change (∑ j : Fin 2, A i j * v j) = _
  rw [Fin.sum_univ_two]

Conclusion "矩阵乘向量可以逐行计算。将向量理解为坐标函数，就能自然地使用有限和与函数外延性。"

/-- A *ᵥ v 的一个坐标等于 A 对应行与 v 的点积。 -/
DefinitionDoc Matrix.mulVec as "Matrix.mulVec" in "线性代数与矩阵"
/-- dotProduct 将两个坐标函数在相同下标处相乘，再对所有下标求和。 -/
DefinitionDoc dotProduct as "dotProduct" in "线性代数与矩阵"
NewDefinition Matrix.mulVec dotProduct
