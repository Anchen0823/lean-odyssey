import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 2
Title "初等行加法与面积"
Introduction "把第二行加上第一行的 t 倍，证明二阶矩阵的行列式保持原值。\n\n相关练习：[有向面积的两个乘积](../determinants/1)。"

Statement (a b c d t : ℝ) : Matrix.det !![a,b;c+t*a,d+t*b] = Matrix.det !![a,b;c,d] := by
  Hint "把两个行列式都写成坐标式。输入 `simp only [Matrix.det_fin_two_of]`。"
  Hint (hidden := true) "含有 t 的两项相互抵消。"
  simp only [Matrix.det_fin_two_of]
  Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
  ring

Conclusion "初等行加法保持面积，可用于消去矩阵中的元素。"
