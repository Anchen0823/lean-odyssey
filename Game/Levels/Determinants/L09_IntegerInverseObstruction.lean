import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 9
Title "挑战：整数逆矩阵的障碍"
Introduction "某个整数矩阵行列式为二。证明不存在整数矩阵 B 能在右侧将它乘成单位矩阵。\n\n所有矩阵元素都在整数中，排除的是满足右侧乘积条件的整数矩阵。 需要回看相关练习时，可打开[循环移动一个矩阵因子](../determinants/7)。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (h : A.det=2) : ¬ ∃ B : Matrix n n ℤ, A*B=1 := by
  rintro ⟨B,prod⟩
  have obstruction := congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_one,h] at obstruction
  omega

Conclusion "两倍的整数不可能是一，从而在整数系数下无法逆转该矩阵。"
