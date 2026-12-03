import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

World "Determinants"
Level 8
Title "挑战：从换坐标证据消去因子"
Introduction "P 与 Q 给出复合为恒等的坐标变换。证明用 P、Q 夹住任意 A 不改变行列式。\n\n矩阵本身可以改变。题面要求核对的是变换前后的行列式。 需要回看相关练习时，可打开[循环移动一个矩阵因子](../determinants/7)。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A P Q : Matrix n n ℝ) (inv : P*Q=1) : ((P*A)*Q).det=A.det := by
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul,Matrix.det_one] at h
  simp only [Matrix.det_mul]
  calc
    _ = A.det*(P.det*Q.det) := by ring
    _ = _ := by rw [h,mul_one]

Conclusion "只需复合为恒等的证据，就能在标量行列式中消去两个坐标变换。"

/-- 单位矩阵的行列式为一。 -/
TheoremDoc Matrix.det_one as "Matrix.det_one" in "矩阵与行列式"
NewTheorem Matrix.det_one
