import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped Matrix

World "Matrices"
Level 8
Title "挑战：先后作用与矩阵积"
Introduction "用矩阵作用和线性映射的两种写法验证复合，确定哪个矩阵先作用。\n\n读清“复合”里哪个映射接收原始向量，哪个接收中间向量。 需要回看相关练习时，可打开[把矩阵解释成线性映射](../matrices/7)。"

Statement (A B : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) : (A * B).mulVecLin v = A.mulVecLin (B.mulVecLin v) := by
  change (A * B) *ᵥ v = A *ᵥ (B *ᵥ v)
  exact Eq.symm (Matrix.mulVec_mulVec v A B)

Conclusion "右侧的矩阵 B 先读取输入，A 再处理它的输出。"

/-- 连续作用两个矩阵等价于先计算它们的乘积。 -/
TheoremDoc Matrix.mulVec_mulVec as "Matrix.mulVec_mulVec" in "矩阵与行列式"
NewTheorem Matrix.mulVec_mulVec
