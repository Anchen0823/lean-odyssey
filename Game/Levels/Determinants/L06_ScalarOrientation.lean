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
Introduction "维修师将三维装置的所有输出同时取反，矩阵由 A 变为 `(-1:ℝ) • A`。绘图师想知道空间取向发生了什么变化。\n\n对整个 n 阶矩阵乘以标量 c，行列式会乘上 c^n，而不是只乘一次 c。本关的下标类型 `Fin 3` 恰好有三个元素。"

Statement (A : Matrix (Fin 3) (Fin 3) ℝ) : ((-1:ℝ) • A).det = -A.det := by
  Hint "用 `Matrix.det_smul` 将标量提出行列式，注意出现的是维数次幂。"
  Hint (hidden := true) "`rw [Matrix.det_smul]` 后用 `norm_num` 计算 `(-1)^3`。"
  rw [Matrix.det_smul]
  norm_num

Conclusion "三维整体反向会使有向体积变号；偶数维的同类变换则不会改变行列式的符号。关键是维数的奇偶性。"

/-- 整体缩放矩阵后，行列式带上缩放常数的维数次幂。 -/
TheoremDoc Matrix.det_smul as "Matrix.det_smul" in "矩阵与行列式"
NewTheorem Matrix.det_smul
