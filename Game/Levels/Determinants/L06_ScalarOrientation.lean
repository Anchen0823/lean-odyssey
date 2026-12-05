import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 6
Title "奇数维空间的反向缩放"
Introduction "在三个实维度上同时把每个输出取反，证明有向体积倍率变号。\n\n相关练习：[转置乘原矩阵](../determinants/5)。"

Statement (A : Matrix (Fin 3) (Fin 3) ℝ) : ((-1:ℝ) • A).det = -A.det := by
  Hint "整体缩放对行列式的因子是标量的维数次幂。输入 `rw [Matrix.det_smul]`。"
  Hint (hidden := true) "Fin 3 恰好有三个指标。"
  rw [Matrix.det_smul]
  Hint (strict := true) "让 Lean 核对目标中的具体数值。输入 `norm_num`。"
  norm_num

Conclusion "奇数维的整体反向改变取向。"

/-- 整体缩放矩阵后，行列式带上缩放常数的维数次幂。 -/
TheoremDoc Matrix.det_smul as "Matrix.det_smul" in "矩阵与行列式"
NewTheorem Matrix.det_smul
