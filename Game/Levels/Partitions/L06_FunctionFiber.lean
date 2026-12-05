import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 6
Title "把函数纤维读成块"
Introduction "只记录函数的输出时，判断两个输入何时落入同一纤维。\n\n相关练习：[在同一块中重建关系](../partitions/5)。"

Statement {α β : Type*} (f : α → β) (x y : α) : Setoid.ker f x y ↔ x ∈ f ⁻¹' {f y} := by
  Hint "像相同等价于其中一个输入属于另一个输出的原像。输入 `exact Setoid.ker_iff_mem_preimage`。"
  Hint (hidden := true) "展开核关系或使用 Setoid.ker_iff_mem_preimage。"
  exact Setoid.ker_iff_mem_preimage

Conclusion "纤维可以把所有输入按输出分类。"

/-- 由函数输出相同定义的等价关系。 -/
DefinitionDoc Setoid.ker as "Setoid.ker" in "集合与划分"

/-- 属于同一函数纤维等价于具有相同的输出。 -/
TheoremDoc Setoid.ker_iff_mem_preimage as "Setoid.ker_iff_mem_preimage" in "集合与划分"
NewDefinition Setoid.ker
NewTheorem Setoid.ker_iff_mem_preimage
