import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 2
Title "逐坐标相加"
Introduction "让两个矩阵在同一对下标处相加，读出矩阵加法的含义。\n\n相关练习：[先行后列](../matrices/1)。"

Statement (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) : (A + B) i j = A i j + B i j := by
  Hint "展开加法，左右两侧就给出同一个整数。输入 `rfl`。"
  Hint (hidden := true) "函数在一对坐标上的加法按定义就是数值相加。"
  rfl

Conclusion "矩阵加法逐项进行，乘法还需要一个中间指标。"
