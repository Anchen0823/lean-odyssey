import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 5
Title "核中的向量之差"
Introduction "工程师找到两个会被测量系统读成零的位移 u、v。他想确认将其中一个从另一个中减去，是否仍然得到一个无法被测出的位移。\n\n把核成员关系都翻译为像等于零，再利用线性映射保持减法。这里要改写的不只有目标，还有上下文里的 hu、hv。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) (hu : u ∈ LinearMap.ker f) (hv : v ∈ LinearMap.ker f) : u - v ∈ LinearMap.ker f := by
  Hint "用 `rw [LinearMap.mem_ker] at hu hv ⊢` 将两份假设和目标都改写成关于 f 的方程。"
  Hint (hidden := true) "接着用 `rw [map_sub, hu, hv, sub_self]`，依次拆开映射、代入两个零并化简。"
  rw [LinearMap.mem_ker] at hu hv ⊢
  rw [map_sub, hu, hv, sub_self]

Conclusion "核对减法封闭。`rw [...] at hu hv ⊢` 表示同时改写两个假设与当前目标，这样抽象的子空间问题就变成了简单的线性等式。"

/-- 保持加法的群同态也保持减法。 -/
TheoremDoc map_sub as "map_sub" in "线性代数与矩阵"
/-- 任意加法群中的元素减去自身等于零。 -/
TheoremDoc sub_self as "sub_self" in "线性代数与矩阵"
NewTheorem map_sub sub_self
