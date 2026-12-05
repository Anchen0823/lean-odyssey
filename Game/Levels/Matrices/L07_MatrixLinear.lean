import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped Matrix

World "Matrices"
Level 7
Title "把矩阵解释成线性映射"
Introduction "维修师不想每次都从矩阵的每个格子开始计算。他把 A 封装成一个线性映射，借用此前学过的线性性质。\n\n`A.mulVecLin` 是矩阵对应的线性映射，求值与 `A *ᵥ v` 按定义一致。证明目标时先使用线性映射的加法保持性质。"

Statement (A : Matrix (Fin 2) (Fin 2) ℤ) (u v : Fin 2 → ℤ) : A.mulVecLin (u + v) = A *ᵥ u + A *ᵥ v := by
  Hint "左侧是线性映射作用于向量和，可以先用 `map_add`。"
  Hint (hidden := true) "`rw [map_add]` 后，剩余两边的求值按定义相同，必要时使用 `rfl`。"
  rw [map_add]
  rfl

Conclusion "具体矩阵运算与抽象线性映射可以互相转换。借助 `mulVecLin`，不必展开全部坐标就能利用线性代数定理。"

/-- 把矩阵表示成作用在坐标向量上的线性映射。 -/
DefinitionDoc Matrix.mulVecLin as "Matrix.mulVecLin" in "线性代数与矩阵"
NewDefinition Matrix.mulVecLin
