import Game.Metadata
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 6
Title "剪切变换保持第二坐标"
Introduction "追踪具体剪切矩阵对两个任意整数坐标的作用。"

Statement (x y : ℤ) : (!![1, 1; 0, 1] *ᵥ ![x, y] : Fin 2 → ℤ) = ![x + y, y] := by
  Hint "证明两个向量相等时，可分别检查下标 0 与 1。"
  Hint (hidden := true) "用 funext 引入下标，再用 fin_cases 检查两个可能。"
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

Conclusion "第一分量吸收了第二分量，第二分量原样保留。"

/-- fin_cases 逐一处理有限类型中的所有可能值。 -/
TacticDoc fin_cases
/-- funext 将两个函数相等的目标转化为对任意输入证明输出相等。 -/
TacticDoc funext
NewTactic fin_cases funext
