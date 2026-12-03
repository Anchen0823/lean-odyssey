import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 2
Title "标量怎样移出映射"
Introduction "识别输入向量的数乘与输出实数的乘法。\n\n相关练习：[线性映射保持向量加法](../linearmaps/1)。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (v : ℝ × ℝ) : f (c • v) = c * f v := by
  Hint "f.map_smul 接受标量 c 和向量 v；在实数上数乘就是乘法。输入 `exact f.map_smul c v`。"
  Hint (hidden := true) "不要先拆向量坐标；映射类型已提供数乘相容性。"
  exact f.map_smul c v

Conclusion "输入与输出可以属于不同空间，同一个标量作用在两侧。"

/-- 将输入中的标量移到映射外面。 -/
TheoremDoc LinearMap.map_smul as "LinearMap.map_smul" in "线性代数与矩阵"
NewTheorem LinearMap.map_smul
