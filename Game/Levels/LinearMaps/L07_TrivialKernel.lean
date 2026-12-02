import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 7
Title "从零核推出单射"
Introduction "将平面的思路迁移到由类型类描述的任意实向量空间。"

Statement (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (h0 : ∀ x, x ∈ LinearMap.ker f → x = 0) : Function.Injective f := by
  Hint "单射的起点是假设 f u = f v，随后研究 u - v。"
  Hint (hidden := true) "用 h0 得出 u-v=0，再通过 sub_eq_zero.mp 返回 u=v。"
  intro u v he
  have hk : u - v ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  exact sub_eq_zero.mp (h0 _ hk)

Conclusion "只要核不含非零向量，两个输入就不能拥有同一输出。"
