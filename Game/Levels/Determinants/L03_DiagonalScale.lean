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
Introduction "导航塔有一台沿每个坐标轴独立缩放的装置，倍率由函数 d 给出。工程师重复使用它 k 次，希望计算整体的有向体积倍率。\n\n`Matrix.diagonal d` 只在对角线上存放各轴的倍率。行列式将一次变换的各个倍率相乘，而矩阵乘方的行列式等于行列式的相应次幂。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (k : ℕ) : ((Matrix.diagonal d)^k).det = (∏ i, d i)^k := by
  Hint "先使用矩阵乘方的行列式公式，再计算对角矩阵的行列式。"
  Hint (hidden := true) "`rw [Matrix.det_pow,Matrix.det_diagonal]`。"
  rw [Matrix.det_pow,Matrix.det_diagonal]

Conclusion "独立的分轴缩放可以通过各轴倍率的乘积描述总体积变化。重复变换则使这一总倍率按次数累乘。"

/-- 对角矩阵的行列式是对角元素之积。 -/
TheoremDoc Matrix.det_diagonal as "Matrix.det_diagonal" in "矩阵与行列式"

/-- 矩阵幂的行列式等于其行列式的幂。 -/
TheoremDoc Matrix.det_pow as "Matrix.det_pow" in "矩阵与行列式"
NewTheorem Matrix.det_diagonal Matrix.det_pow
