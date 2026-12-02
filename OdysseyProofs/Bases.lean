import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace OdysseyTest.Bases

/-- 读取第 i 个基向量的第 j 个坐标 -/
theorem unitCoordinate {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (i j : Fin n) : b.repr (b i) j = if i = j then 1 else 0 := by
  rw [b.repr_self, Finsupp.single_apply]

/-- 坐标函数读取和向量 -/
theorem coordinateSum {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x y : V) (i : Fin n) : b.repr (x+y) i = b.repr x i + b.repr y i := by
  exact congrArg (fun z : Fin n →₀ K => z i) (b.repr.map_add x y)

/-- 缩放一个基向量 -/
theorem scaledBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (c : K) (i : Fin n) : b.repr (c • b i) i = c := by
  rw [map_smul, Finsupp.smul_apply, b.repr_self_apply]
  simp

/-- 由有限坐标恢复向量 -/
theorem reconstruct {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x : V) : (∑ i, b.repr x i • b i) = x := by
  exact b.sum_repr x

/-- 所有坐标为零 -/
theorem zeroCoordinates {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x : V) (hx : ∀ i, b.repr x i = 0) : x = 0 := by
  apply b.repr.injective
  ext i
  simpa using hx i

/-- 基向量决定线性映射 -/
theorem determineMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (f g : V →ₗ[K] V) (h : ∀ i, f (b i) = g (b i)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [← b.sum_repr x, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, h]

/-- 从有限基读出维数 -/
theorem countDimensions {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) : Module.finrank K V = n := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- 挑战：把一组坐标翻译为另一组 -/
theorem changeCoordinates {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) {m : ℕ} (c : Module.Basis (Fin m) K V) (x : V) (i : Fin n) : b.repr x i = ∑ j, b.repr (c j) i * c.repr x j := by
  conv_lhs => rw [← c.sum_repr x]
  simp_rw [map_sum, map_smul, Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro j _
  rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- 挑战：排除多出一个方向的基 -/
theorem incompatibleSize {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) : ¬ Nonempty (Module.Basis (Fin (n+1)) K V) := by
  rintro ⟨c⟩
  have same := Eq.trans (Eq.symm (Module.finrank_eq_card_basis b)) (Module.finrank_eq_card_basis c)
  simp only [Fintype.card_fin] at same
  omega

end OdysseyTest.Bases
