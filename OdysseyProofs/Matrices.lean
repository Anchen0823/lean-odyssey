import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped Matrix

namespace OdysseyTest.Matrices

/-- 先行后列 -/
theorem readEntry (A : Matrix (Fin 2) (Fin 3) ℤ) (i : Fin 2) (j : Fin 3) : A.transpose j i = A i j := by
  exact Matrix.transpose_apply A j i

/-- 逐坐标相加 -/
theorem sumEntry (A B : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) : (A + B) i j = A i j + B i j := by
  exact Matrix.add_apply A B i j

/-- 内层指标消失 -/
theorem rowTimesColumn (A : Matrix (Fin 2) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 4) ℤ) (i : Fin 2) (k : Fin 4) : (A * B) i k = ∑ j : Fin 3, A i j * B j k := by
  rfl

/-- 手算右上角的两个乘积 -/
theorem offDiagonal (A B : Matrix (Fin 2) (Fin 2) ℤ) : (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  exact (Matrix.two_mul_expl A B).2.1

/-- 用一行读取向量 -/
theorem rowAction (A : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) (i : Fin 2) : (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- 剪切变换保持第二坐标 -/
theorem coordinateShear (x y : ℤ) : (!![1, 1; 0, 1] *ᵥ ![x, y] : Fin 2 → ℤ) = ![x + y, y] := by
  apply funext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- 把矩阵解释成线性映射 -/
theorem matrixLinear (A : Matrix (Fin 2) (Fin 2) ℤ) (u v : Fin 2 → ℤ) : A.mulVecLin (u + v) = A *ᵥ u + A *ᵥ v := by
  exact Matrix.mulVec_add A u v

/-- 挑战：先后作用与矩阵积 -/
theorem composeActions (A B : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) : (A * B).mulVecLin v = A.mulVecLin (B.mulVecLin v) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]

/-- 挑战：两次变换不能换序 -/
theorem noncommuting : let A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]; let B : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]; A * B ≠ B * A := by
  decide

end OdysseyTest.Matrices
