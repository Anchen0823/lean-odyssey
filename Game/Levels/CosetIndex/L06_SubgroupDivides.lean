import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 6
Title "从嵌套关系推出阶的整除"
Introduction "H 是 K 的子群且 K 的阶为二十。证明 H 的阶整除二十。"

Statement {G : Type*} [Group G] (H K : Subgroup G) (nest : H ≤ K) (size : Nat.card K=20) : Nat.card H ∣ 20 := by
  Hint "子群包含关系给出连接两个群大小的整除证据。"
  Hint (hidden := true) "最后把 K 的基数换回具体数值。"
  rw [← size]
  exact Subgroup.card_dvd_of_le nest

Conclusion "整除比单独比较大小更能排除不可能的子群规格。"

/-- 较小子群的阶整除较大子群的阶。 -/
TheoremDoc Subgroup.card_dvd_of_le as "Subgroup.card_dvd_of_le" in "群作用与指数"
NewTheorem Subgroup.card_dvd_of_le
