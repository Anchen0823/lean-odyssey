import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 6
Title "把函数纤维读成块"
Introduction "转运站不再保存输入编号，只保存函数 f 的输出。档案员将所有能到达同一输出的输入分到一组。\n\n`Setoid.ker f` 是由函数值相等定义的等价关系，并不要求 f 是群同态或线性映射。某个输出的原像称为纤维。"

Statement {α β : Type*} (f : α → β) (x y : α) : Setoid.ker f x y ↔ x ∈ f ⁻¹' {f y} := by
  Hint "展开左侧，得到 f x=f y；再展开右侧的原像与单点集合成员条件。"
  Hint (hidden := true) "`exact Setoid.ker_iff_mem_preimage`。"
  exact Setoid.ker_iff_mem_preimage

Conclusion "对普通函数而言，核关系记录哪些输入无法通过输出区分。同一纤维中的元素具有同一个观测值。"

/-- 由函数输出相同定义的等价关系。 -/
DefinitionDoc Setoid.ker as "Setoid.ker" in "集合与划分"

/-- 属于同一函数纤维等价于具有相同的输出。 -/
TheoremDoc Setoid.ker_iff_mem_preimage as "Setoid.ker_iff_mem_preimage" in "集合与划分"
NewDefinition Setoid.ker
NewTheorem Setoid.ker_iff_mem_preimage
