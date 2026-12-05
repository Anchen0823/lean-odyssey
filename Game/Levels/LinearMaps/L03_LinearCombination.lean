import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 3
Title "比较线性组合的像"
Introduction "高塔同时接收两个方向的位移，并分别赋予权重 a、b。工程师想用单独测出的两个读数直接计算合成位移的读数。\n\n将前两关的规律结合：先把映射内最外层的加法拆开，再把每个标量分别移到映射外面。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) (u v : ℝ × ℝ) : f (a • u + b • v) = a * f u + b * f v := by
  Hint "先用 `map_add` 拆开最外层加法。新表达式中的两项各自需要什么规则？"
  Hint (hidden := true) "`rw [map_add, f.map_smul, f.map_smul]` 后，如果仍有定义上相同的等式，用 `rfl` 完成。"
  rw [map_add, f.map_smul, f.map_smul]
  rfl

Conclusion "线性映射保持线性组合的系数。这解释了为什么知道一组基向量的像，就能计算它们的线性组合的像。"
