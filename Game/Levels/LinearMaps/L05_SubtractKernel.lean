import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 5
Title "核中的向量之差"
Introduction "通过像等于零，证明核在向量减法下封闭。\n\n相关练习：[读出核的成员条件](../linearmaps/4)。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) (hu : u ∈ LinearMap.ker f) (hv : v ∈ LinearMap.ker f) : u - v ∈ LinearMap.ker f := by
  Hint "把 hu、hv 和目标都改写成关于 f 的方程。输入 `rw [LinearMap.mem_ker] at hu hv ⊢`。"
  Hint (hidden := true) "先用 LinearMap.mem_ker，再用 map_sub 和两个已知的零。"
  rw [LinearMap.mem_ker] at hu hv ⊢
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [map_sub, hu, hv, sub_self]`。"
  rw [map_sub, hu, hv, sub_self]

Conclusion "子空间封闭性可以从线性方程直接读出。"

/-- 保持加法的群同态也保持减法。 -/
TheoremDoc map_sub as "map_sub" in "线性代数与矩阵"
/-- 任意加法群中的元素减去自身等于零。 -/
TheoremDoc sub_self as "sub_self" in "线性代数与矩阵"
NewTheorem map_sub sub_self
