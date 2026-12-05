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
Introduction "维修师在消去矩阵的第二行元素时，将第一行的 t 倍加到第二行。他需要确认这次行变换不会改变有向面积。\n\n先用上一关的二阶公式计算变换前后的行列式，再比较其中含 t 的项。"

Statement (a b c d t : ℝ) : Matrix.det !![a,b;c+t*a,d+t*b] = Matrix.det !![a,b;c,d] := by
  Hint "用二阶行列式公式展开左右两边。"
  Hint (hidden := true) "`simp only [Matrix.det_fin_two_of]` 后，用 `ring` 验证含 t 的项抵消。"
  simp only [Matrix.det_fin_two_of]
  ring

Conclusion "将一行的倍数加到另一行不会改变行列式。这解释了为什么可以通过适当的消元步骤简化行列式计算。"
