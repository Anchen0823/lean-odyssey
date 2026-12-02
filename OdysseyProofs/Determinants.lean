import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Matrix

namespace OdysseyTest.Determinants

/-- 有向面积的两个乘积 -/
theorem signedArea (a b c d : ℝ) : Matrix.det !![a,c;b,d] = a*d-b*c := by
  simp only [Matrix.det_fin_two_of]
  ring

/-- 初等行加法与面积 -/
theorem rowAddition (a b c d t : ℝ) : Matrix.det !![a,b;c+t*a,d+t*b] = Matrix.det !![a,b;c,d] := by
  rw [Matrix.det_fin_two_of,Matrix.det_fin_two_of]
  ring

/-- 分轴缩放的总倍率 -/
theorem diagonalScale {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (k : ℕ) : ((Matrix.diagonal d)^k).det = (∏ i, d i)^k := by
  simp [Matrix.det_pow,Matrix.det_diagonal]

/-- 重复行会使复合变换退化 -/
theorem repeatedRow {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) (i j : n) (hij : i ≠ j) (h : A i=A j) : (A*B).det=0 := by
  have z : A.det=0 := Matrix.det_zero_of_row_eq hij h
  simp [Matrix.det_mul,z]

/-- 转置乘原矩阵 -/
theorem gramDeterminant {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : 0 ≤ (A.transpose*A).det := by
  simpa [Matrix.det_mul,Matrix.det_transpose,pow_two] using sq_nonneg A.det

/-- 奇数维空间的反向缩放 -/
theorem scalarOrientation (A : Matrix (Fin 3) (Fin 3) ℝ) : ((-1:ℝ) • A).det = -A.det := by
  have eqn := Matrix.det_smul A (-1:ℝ)
  norm_num at eqn ⊢
  exact eqn

/-- 循环移动一个矩阵因子 -/
theorem cyclicProduct {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℝ) : ((A*B)*C).det=((B*C)*A).det := by
  rw [mul_assoc,Matrix.det_mul_comm A (B*C)]

/-- 挑战：从换坐标证据消去因子 -/
theorem conjugationInvariant {n : Type*} [Fintype n] [DecidableEq n] (A P Q : Matrix n n ℝ) (inv : P*Q=1) : ((P*A)*Q).det=A.det := by
  rw [mul_assoc,Matrix.det_mul_comm P (A*Q),mul_assoc]
  have h := congrArg Matrix.det inv
  rw [Matrix.det_mul,Matrix.det_one] at h
  simp only [Matrix.det_mul]
  rw [mul_comm Q.det P.det,h,mul_one]

/-- 挑战：整数逆矩阵的障碍 -/
theorem integerInverseObstruction {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (h : A.det=2) : ¬ ∃ B : Matrix n n ℤ, A*B=1 := by
  intro witness
  obtain ⟨B,prod⟩ := witness
  have impossible : (2:ℤ)*B.det=1 := by rw [← h,← Matrix.det_mul,prod,Matrix.det_one]
  omega

end OdysseyTest.Determinants
