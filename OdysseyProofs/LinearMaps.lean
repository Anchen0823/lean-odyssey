import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith

namespace OdysseyTest.LinearMaps

/-- 线性映射保持向量加法 -/
theorem addVectors (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) : f (u + v) = f u + f v := by
  exact f.toAddMonoidHom.map_add u v

/-- 标量怎样移出映射 -/
theorem scale (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (v : ℝ × ℝ) : f (c • v) = c * f v := by
  simpa only [smul_eq_mul] using (map_smul f c v)

/-- 比较线性组合的像 -/
theorem linearCombination (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) (u v : ℝ × ℝ) : f (a • u + b • v) = a * f u + b * f v := by
  exact (map_add f _ _).trans (congrArg₂ (· + ·) (f.map_smul a u) (f.map_smul b v))

/-- 读出核的成员条件 -/
theorem readKernel (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (v : ℝ × ℝ) : v ∈ LinearMap.ker f ↔ f v = 0 := by
  exact LinearMap.mem_ker

/-- 核中的向量之差 -/
theorem subtractKernel (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) (hu : u ∈ LinearMap.ker f) (hv : v ∈ LinearMap.ker f) : u - v ∈ LinearMap.ker f := by
  exact (LinearMap.ker f).sub_mem hu hv

/-- 同像向量相差多少 -/
theorem sameFiber (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) : f u = f v ↔ u - v ∈ LinearMap.ker f := by
  constructor
  · intro he
    exact LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])
  · intro he
    exact sub_eq_zero.mp (by simpa only [map_sub] using LinearMap.mem_ker.mp he)

/-- 从零核推出单射 -/
theorem trivialKernel (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (h0 : ∀ x, x ∈ LinearMap.ker f → x = 0) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  exact LinearMap.ker_eq_bot'.mpr (fun v h => h0 v (LinearMap.mem_ker.mpr h))

/-- 挑战：坐标和映射的核 -/
theorem projection (p : ℝ × ℝ) : p ∈ LinearMap.ker (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) ↔ p.1 = -p.2 := by
  rw [LinearMap.mem_ker]
  change p.1 + p.2 = 0 ↔ _
  constructor <;> intro h <;> linarith

end OdysseyTest.LinearMaps
