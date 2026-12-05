import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 7
Title "从零核推出单射"
Introduction "高塔准备升级测量设备，工程师希望保证不同输入一定产生不同读数。\n\n这一关不再局限于平面和实数输出：V、W 都是实向量空间，方括号中的类型类假设提供加法群与标量作用。假设 h0 说明核中只有零向量。证明 f 单射时，从任意两个具有相同输出的输入开始。"

Statement (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (h0 : ∀ x, x ∈ LinearMap.ker f → x = 0) : Function.Injective f := by
  Hint "展开单射目标。根据 he : f u = f v，先建立中间结论 `u - v ∈ LinearMap.ker f`。"
  Hint (hidden := true) "用 `LinearMap.mem_ker`、`map_sub`、he 和 `sub_self` 证明核成员关系 hk，再用 `sub_eq_zero.mp (h0 _ hk)` 得到 u = v。"
  intro u v he
  have hk : u - v ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  exact sub_eq_zero.mp (h0 _ hk)

Conclusion "如果核中只有零向量，同像输入之差就只能为零，因此两个输入必须相同。你已将核的几何意义转化成线性映射的单射判据。"
