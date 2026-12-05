import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 1
Title "有向面积的两个乘积"
Introduction "绘图师用两条平面向量 (a,b)、(c,d) 确定一个平行四边形，希望计算它的有向面积。\n\n题面中的矩阵将两条向量分别放在第一列和第二列。`Matrix.det` 是行列式；对二阶实矩阵，它等于主对角线乘积减去副对角线乘积。"

Statement (a b c d : ℝ) : Matrix.det !![a,c;b,d] = a*d-b*c := by
  Hint "仔细核对 `!![a,c;b,d]` 中的行、列位置。"
  Hint (hidden := true) "用 `rw [Matrix.det_fin_two_of,mul_comm c b]` 将行列式化为题面的表达式。"
  rw [Matrix.det_fin_two_of,mul_comm c b]

Conclusion "二维行列式的绝对值对应面积，符号记录取向。因此交换两列会改变有向面积的符号。"

/-- 方阵的行列式，乘积转化为标量乘积。 -/
DefinitionDoc Matrix.det as "Matrix.det" in "线性代数与矩阵"

/-- 二阶矩阵的行列式等于两个对角乘积之差。 -/
TheoremDoc Matrix.det_fin_two_of as "Matrix.det_fin_two_of" in "矩阵与行列式"
NewDefinition Matrix.det
NewTheorem Matrix.det_fin_two_of
