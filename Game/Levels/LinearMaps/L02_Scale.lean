import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 2
Title "标量怎样移出映射"
Introduction "测量师把向量 v 按实数 c 缩放，想比较先缩放再测量与先测量再缩放的结果。\n\n`c • v` 表示标量 c 对向量 v 的数乘。输出空间是实数，因此输出端的数乘就是普通乘法。无需展开二维向量的坐标。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (v : ℝ × ℝ) : f (c • v) = c * f v := by
  Hint "`f.map_smul` 需要给出一个标量和一个向量。当前目标里对应的参数是什么？"
  Hint (hidden := true) "输入 `exact f.map_smul c v`；输出端的实数数乘与乘法按定义相同。"
  exact f.map_smul c v

Conclusion "输入和输出不必属于同一个空间，但标量的作用必须与线性映射相容。这是线性映射的另一条基本性质。"

/-- 将输入中的标量移到映射外面。 -/
TheoremDoc LinearMap.map_smul as "LinearMap.map_smul" in "线性代数与矩阵"
NewTheorem LinearMap.map_smul
