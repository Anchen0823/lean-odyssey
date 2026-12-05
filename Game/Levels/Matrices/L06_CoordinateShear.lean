import Game.Metadata
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul

open scoped Matrix

World "Matrices"
Level 6
Title "剪切变换保持第二坐标"
Introduction "高塔安装了剪切装置，矩阵第一行为 (1, 1)，第二行为 (0, 1)。输入向量的两个坐标是 x、y，需要核验输出是 (x + y, y)。\n\n两个向量本质上是函数。使用 `funext` 将函数相等变成逐坐标相等，再用 `fin_cases` 枚举两个可能的下标。"

Statement (x y : ℤ) : (!![1, 1; 0, 1] *ᵥ ![x, y] : Fin 2 → ℤ) = ![x + y, y] := by
  Hint "先 `funext i`，然后 `fin_cases i`，将目标拆为第 0 与第 1 个坐标。"
  Hint (hidden := true) "每一支可用 `simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]` 展开点积并化简。"
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

Conclusion "剪切使第一坐标加上第二坐标，而第二坐标保持不变。`funext` 与 `fin_cases` 适合在有限维具体坐标上验证变换公式。"

/-- fin_cases 逐一处理有限类型中的所有可能值。 -/
TacticDoc fin_cases
/-- funext 将两个函数相等的目标转化为对任意输入证明输出相等。 -/
TacticDoc funext
NewTactic fin_cases funext
