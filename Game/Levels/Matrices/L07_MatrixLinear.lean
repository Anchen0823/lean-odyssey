import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped Matrix

World "Matrices"
Level 7
Title "把矩阵解释成线性映射"
Introduction "把同一个矩阵同时读作坐标计算和整数模上的线性映射，检验其加法律。\n\n相关练习：[剪切变换保持第二坐标](../matrices/6)。"

Statement (A : Matrix (Fin 2) (Fin 2) ℤ) (u v : Fin 2 → ℤ) : A.mulVecLin (u + v) = A *ᵥ u + A *ᵥ v := by
  Hint "左侧使用线性映射自带的加法律，再读出它在向量上的值。输入 `rw [map_add]`。"
  Hint (hidden := true) "用 map_add 展开后，mulVecLin 的取值与 mulVec 定义相同。"
  rw [map_add]
  Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
  rfl

Conclusion "mulVecLin 把基于坐标的运算接到抽象线性映射的定理上。"

/-- 把矩阵表示成作用在坐标向量上的线性映射。 -/
DefinitionDoc Matrix.mulVecLin as "Matrix.mulVecLin" in "线性代数与矩阵"
NewDefinition Matrix.mulVecLin
