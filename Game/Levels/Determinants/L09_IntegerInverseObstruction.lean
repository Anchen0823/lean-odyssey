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
Introduction "档案员试图用整数矩阵 B 撤销整数矩阵 A 表示的变换，并要求 A*B 为单位矩阵。已知 A 的行列式为 2。\n\n这是独立挑战。请证明不存在这样的整数矩阵 B。注意系数类型是 ℤ，而不是 ℝ。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (h : A.det=2) : ¬ ∃ B : Matrix n n ℤ, A*B=1 := by
  rintro ⟨B,prod⟩
  have obstruction := congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_one,h] at obstruction
  omega

Conclusion "若 A*B=1，则取行列式后得到 2*det(B)=1，但整数不存在这样的值。因此 A 虽可能在实数上可逆，却不能拥有整数系数的右逆。"
