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
Introduction "第一列取 (a,b)，第二列取 (c,d)，给出有序平行四边形的有向面积。\n\n相关练习：[把矩阵解释成线性映射](../matrices/7)。"

Statement (a b c d : ℝ) : Matrix.det !![a,c;b,d] = a*d-b*c := by
  Hint "注意输入是两列，各自的坐标要落在矩阵对应的位置。输入 `rw [Matrix.det_fin_two_of,mul_comm c b]`。"
  Hint (hidden := true) "二阶行列式是主对角乘积减反对角乘积。"
  rw [Matrix.det_fin_two_of,mul_comm c b]

Conclusion "交换两列会改变有向面积的符号。"

/-- 方阵的行列式，乘积转化为标量乘积。 -/
DefinitionDoc Matrix.det as "Matrix.det" in "线性代数与矩阵"

/-- 二阶矩阵的行列式等于两个对角乘积之差。 -/
TheoremDoc Matrix.det_fin_two_of as "Matrix.det_fin_two_of" in "矩阵与行列式"
NewDefinition Matrix.det
NewTheorem Matrix.det_fin_two_of
