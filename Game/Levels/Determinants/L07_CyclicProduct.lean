import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 7
Title "循环移动一个矩阵因子"
Introduction "三台装置分别由 A、B、C 表示。工程师不保证改变执行顺序后的整个矩阵相同，但希望证明循环移位不会改变总体积倍率。\n\n行列式将矩阵乘法转为实数乘法。即使矩阵不交换，它们的行列式仍然是可以交换相乘的标量。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℝ) : ((A*B)*C).det=((B*C)*A).det := by
  Hint "将等式两边的三重矩阵乘积逐层改写为行列式的乘积。"
  Hint (hidden := true) "使用 `simp only [Matrix.det_mul]`，再用 `ring`。"
  simp only [Matrix.det_mul]
  ring

Conclusion "原矩阵不同不代表其行列式一定不同。行列式作为标量不变量，只保留了变换的一部分信息。"

/-- 两因子相乘可在取行列式后换序。 -/
TheoremDoc Matrix.det_mul_comm as "Matrix.det_mul_comm" in "矩阵与行列式"
NewTheorem Matrix.det_mul_comm
