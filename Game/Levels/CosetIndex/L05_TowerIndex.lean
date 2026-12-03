import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 5
Title "嵌套子群的指数相乘"
Introduction "已知 K 在 G 中指数为三且 H 在 K 中相对指数为四，求 H 在 G 中的指数。\n\n相关练习：[用陪集数读指数](../cosetindex/4)。"

Statement {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (inside : H.relIndex K=4) (outside : K.index=3) : H.index=12 := by
  Hint "先沿 H 到 K，再沿 K 到 G。输入 `rw [← Subgroup.relIndex_mul_index nest,inside,outside]`。"
  Hint (hidden := true) "嵌套关系使两个不同层次的指数能够相乘。"
  rw [← Subgroup.relIndex_mul_index nest,inside,outside]

Conclusion "在链式分组中必须保留每个指数对应的环境群。"

/-- 相对于另一子群计算指数。 -/
DefinitionDoc Subgroup.relIndex as "Subgroup.relIndex" in "群与环"

/-- 嵌套子群沿链的相对指数相乘。 -/
TheoremDoc Subgroup.relIndex_mul_index as "Subgroup.relIndex_mul_index" in "群作用与指数"
NewDefinition Subgroup.relIndex
NewTheorem Subgroup.relIndex_mul_index
