import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 3
Title "分轴缩放的总倍率"
Introduction "一个对角变换重复 k 次，求其有向体积倍率。\n\n相关练习：[初等行加法与面积](../determinants/2)。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (k : ℕ) : ((Matrix.diagonal d)^k).det = (∏ i, d i)^k := by
  Hint "先计算单次变换的行列式。输入 `rw [Matrix.det_pow,Matrix.det_diagonal]`。"
  Hint (hidden := true) "矩阵乘方变为标量乘方。"
  rw [Matrix.det_pow,Matrix.det_diagonal]

Conclusion "每一坐标的缩放共同决定总体积的变化。"

/-- 对角矩阵的行列式是对角元素之积。 -/
TheoremDoc Matrix.det_diagonal as "Matrix.det_diagonal" in "矩阵与行列式"

/-- 矩阵幂的行列式等于其行列式的幂。 -/
TheoremDoc Matrix.det_pow as "Matrix.det_pow" in "矩阵与行列式"
NewTheorem Matrix.det_diagonal Matrix.det_pow
