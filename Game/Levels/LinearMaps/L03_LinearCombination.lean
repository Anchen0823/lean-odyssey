import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 3
Title "比较线性组合的像"
Introduction "先拆加法，再逐项提出系数，比较两个向量的线性组合。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) (u v : ℝ × ℝ) : f (a • u + b • v) = a * f u + b * f v := by
  Hint "先处理表达式最外层的加法，保留每一项内部的数乘。"
  Hint (hidden := true) "两次使用 f.map_smul 后，实数上的 • 按定义是乘法。"
  rw [map_add, f.map_smul, f.map_smul]
  rfl

Conclusion "线性映射保留同一组线性组合系数。"
