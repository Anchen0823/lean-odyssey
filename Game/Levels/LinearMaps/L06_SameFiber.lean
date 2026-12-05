import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 6
Title "同像向量相差多少"
Introduction "把两个输出相同的问题转为一次核成员检验。\n\n相关练习：[核中的向量之差](../linearmaps/5)。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) : f u = f v ↔ u - v ∈ LinearMap.ker f := by
  Hint "减法保持性会把 f (u-v) 转成 f u-f v。输入 `rw [LinearMap.mem_ker, map_sub]`。"
  Hint (hidden := true) "在两个方向中都用到 sub_eq_zero 的等价关系。"
  rw [LinearMap.mem_ker, map_sub]
  Hint (strict := true) "对照左栏与目标。`sub_eq_zero.symm` 的类型正好是要交出的结论。输入 `exact sub_eq_zero.symm`。"
  exact sub_eq_zero.symm

Conclusion "同一个输出的所有输入，彼此相差一个核中的向量。"
