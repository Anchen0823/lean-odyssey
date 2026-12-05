import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped Matrix

World "Matrices"
Level 8
Title "挑战：先后作用与矩阵积"
Introduction "高塔的两台装置 B、A 依次处理同一个向量 v。工程师希望用一个矩阵代替这两次操作，并核验结果一致。\n\n这是独立挑战。题面同时使用矩阵积与线性映射的求值记号，请证明两种处理方式相等。"

Statement (A B : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) : (A * B).mulVecLin v = A.mulVecLin (B.mulVecLin v) := by
  change (A * B) *ᵥ v = A *ᵥ (B *ᵥ v)
  exact Eq.symm (Matrix.mulVec_mulVec v A B)

Conclusion "AB 对应先执行 B，再执行 A。这与函数复合一样，运算的书写顺序和实际作用顺序相反。"

/-- 连续作用两个矩阵等价于先计算它们的乘积。 -/
TheoremDoc Matrix.mulVec_mulVec as "Matrix.mulVec_mulVec" in "矩阵与行列式"
NewTheorem Matrix.mulVec_mulVec
