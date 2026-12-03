import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 4
Title "加上理想元素保持商类"
Introduction "沿着商映射计算和的像，追踪那一项为何消失。\n\n相关练习：[计算两个余类是否相等](../quotientrings/3)。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (x t : R) (ht : t ∈ I) : Ideal.Quotient.mk I (x+t) = Ideal.Quotient.mk I x := by
  Hint "用 map_add 展开，再用零类判据将 t 的像替成零。输入 `rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ht, add_zero]`。"
  Hint (hidden := true) "用 Ideal.Quotient.eq_zero_iff_mem.mpr ht 计算 t 的像。"
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ht, add_zero]

Conclusion "这条等式说明了同一个商类为什么有多个写法。"

/-- 一个环元素加零得到自身。 -/
TheoremDoc add_zero as "add_zero" in "环与商环"
NewTheorem add_zero
