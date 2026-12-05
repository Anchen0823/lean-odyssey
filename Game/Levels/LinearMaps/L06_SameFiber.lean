import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 6
Title "同像向量相差多少"
Introduction "两次测量 u、v 得到相同的读数。工程师想判断它们之间的位移差 u - v 是否正好落在测量系统的核中。\n\n这是连接核与信息丢失的关键等价关系。将右侧的核成员关系展开，再用保持减法的公式把它化成关于 f u 和 f v 的方程。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) : f u = f v ↔ u - v ∈ LinearMap.ker f := by
  Hint "先 `rw [LinearMap.mem_ker, map_sub]`，观察右侧变成了什么方程。"
  Hint (hidden := true) "`sub_eq_zero` 的方向是差为零等价于两项相等。此处可用 `exact sub_eq_zero.symm`。"
  rw [LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.symm

Conclusion "同一个输出对应的所有输入，彼此只相差一个核中的向量。核因此决定了线性观测中无法辨认的方向。"
