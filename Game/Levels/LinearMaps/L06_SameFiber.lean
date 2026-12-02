import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 6
Title "同像向量相差多少"
Introduction "把两个输出相同的问题转为一次核成员检验。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) : f u = f v ↔ u - v ∈ LinearMap.ker f := by
  Hint "减法保持性会把 f (u-v) 转成 f u-f v。"
  Hint (hidden := true) "在两个方向中都用到 sub_eq_zero 的等价关系。"
  rw [LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.symm

Conclusion "同一个输出的所有输入，彼此相差一个核中的向量。"
