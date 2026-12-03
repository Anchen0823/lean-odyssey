import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 7
Title "循环移动一个矩阵因子"
Introduction "三次变换一般不能换序；证明把乘积 ABC 循环写成 BCA 后行列式相同。\n\n相关练习：[奇数维空间的反向缩放](../determinants/6)。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℝ) : ((A*B)*C).det=((B*C)*A).det := by
  Hint "把矩阵乘积的行列式写成标量的乘积。输入 `simp only [Matrix.det_mul]`。"
  Hint (hidden := true) "也可先用矩阵乘法结合律，再用两因子行列式交换律。"
  simp only [Matrix.det_mul]
  Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
  ring

Conclusion "标量不变量可以相等，即使原矩阵并不相等。"

/-- 两因子相乘可在取行列式后换序。 -/
TheoremDoc Matrix.det_mul_comm as "Matrix.det_mul_comm" in "矩阵与行列式"
NewTheorem Matrix.det_mul_comm
