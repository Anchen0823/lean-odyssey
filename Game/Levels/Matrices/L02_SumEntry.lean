import Game.Metadata
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 2
Title "逐坐标相加"
Introduction "工程师把两份尺寸相同的读数表叠加，希望检查合成表中的任意一个格子。\n\n矩阵加法按对应位置逐项进行。固定 i、j 后，左边的矩阵加法就只是两个整数相加。"

Statement (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) : (A + B) i j = A i j + B i j := by
  Hint "将 `(A + B) i j` 按矩阵加法的定义展开。"
  Hint (hidden := true) "试用 `rfl` 比较两边。"
  rfl

Conclusion "矩阵加法不会混合不同位置的数据。接下来矩阵乘法则会通过中间下标，将一整行和一整列连接起来。"
