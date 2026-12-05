import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 5
Title "用一行读取向量"
Introduction "给定矩阵的一行，计算它作用在未知二维向量上的对应坐标。\n\n相关练习：[手算右上角的两个乘积](../matrices/4)。"

Statement (A : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) (i : Fin 2) : (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 := by
  Hint "mulVec 的每个坐标是一行与输入向量的点积。输入 `change (∑ j : Fin 2, A i j * v j) = _`。"
  Hint (hidden := true) "用 change 将乘向量的一个坐标写成 ∑ j, A i j * v j。"
  change (∑ j : Fin 2, A i j * v j) = _
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [Fin.sum_univ_two]`。"
  rw [Fin.sum_univ_two]

Conclusion "把列向量的两个分量代回公式，就能计算坐标变换。"

/-- A *ᵥ v 的一个坐标等于 A 对应行与 v 的点积。 -/
DefinitionDoc Matrix.mulVec as "Matrix.mulVec" in "线性代数与矩阵"
/-- dotProduct 将两个坐标函数在相同下标处相乘，再对所有下标求和。 -/
DefinitionDoc dotProduct as "dotProduct" in "线性代数与矩阵"
NewDefinition Matrix.mulVec dotProduct
