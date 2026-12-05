import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 5
Title "嵌套子群的指数相乘"
Introduction "神殿的档案采用两级分类：先按 K 将整个群 G 分类，再在每个 K 的范围内按更小的子群 H 分类。\n\n`H.relIndex K` 表示 H 相对于 K 的指数，`K.index` 则表示 K 在 G 中的指数。当 H≤K 时，这两个层次的指数能够相乘，得到 H 在 G 中的指数。"

Statement {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (inside : H.relIndex K=4) (outside : K.index=3) : H.index=12 := by
  Hint "利用 `Subgroup.relIndex_mul_index nest`，将 H.index 改写为两个层次的指数乘积。"
  Hint (hidden := true) "`rw [← Subgroup.relIndex_mul_index nest,inside,outside]`。"
  rw [← Subgroup.relIndex_mul_index nest,inside,outside]

Conclusion "嵌套子群的指数满足乘法公式。计算时应始终明确每个指数所对应的环境群，不能把相对指数与全局指数混为一谈。"

/-- 相对于另一子群计算指数。 -/
DefinitionDoc Subgroup.relIndex as "Subgroup.relIndex" in "陪集与指数"

/-- 嵌套子群沿链的相对指数相乘。 -/
TheoremDoc Subgroup.relIndex_mul_index as "Subgroup.relIndex_mul_index" in "陪集与指数"
NewDefinition Subgroup.relIndex
NewTheorem Subgroup.relIndex_mul_index
