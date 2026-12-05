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
Introduction "同一个线性变换需要在新的坐标系中表示。题面用 P、Q 描述一对满足 P*Q=1 的变换，并将 A 改写成 P*A*Q。\n\n这是独立挑战。请在不额外假设矩阵可以交换的情况下，证明变换前后的行列式相同。"

Statement {n : Type*} [Fintype n] [DecidableEq n] (A P Q : Matrix n n ℝ) (inv : P*Q=1) : ((P*A)*Q).det=A.det := by
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul,Matrix.det_one] at h
  simp only [Matrix.det_mul]
  calc
    _ = A.det*(P.det*Q.det) := by ring
    _ = _ := by rw [h,mul_one]

Conclusion "对 P*Q=1 取行列式，可知两个坐标变换的倍率乘积为 1。将矩阵乘积改写为标量乘积后，就能消去这两个倍率，得到换基不变性。"

/-- 单位矩阵的行列式为一。 -/
TheoremDoc Matrix.det_one as "Matrix.det_one" in "矩阵与行列式"
NewTheorem Matrix.det_one
