import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 6
Title "从嵌套关系推出阶的整除"
Introduction "档案员知道子群 K 共有 20 个元素，并且另一子群 H 包含于 K。他希望在枚举 H 的具体元素之前，先排除一些不可能的大小。\n\n有限子群的阶满足拉格朗日整除关系。题面的包含关系 H≤K 可以直接转化为 `Nat.card H ∣ Nat.card K`。"

Statement {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (size : Nat.card K=20) : Nat.card H ∣ 20 := by
  Hint "先用 `rw [← size]` 将目标中的 20 换回 K 的基数。"
  Hint (hidden := true) "`exact Subgroup.card_dvd_of_le nest`。"
  rw [← size]
  exact Subgroup.card_dvd_of_le nest

Conclusion "H 的阶必须整除 20，而不仅仅是不超过 20。整除条件可以排除很多单靠大小比较无法排除的候选值。"

/-- 较小子群的阶整除较大子群的阶。 -/
TheoremDoc Subgroup.card_dvd_of_le as "Subgroup.card_dvd_of_le" in "群作用与指数"
NewTheorem Subgroup.card_dvd_of_le
