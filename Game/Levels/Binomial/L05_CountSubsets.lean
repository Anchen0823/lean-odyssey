import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 5
Title "用有限集合实现按大小计数"
Introduction "让二项式系数与实际有限集合的基数对应，读出 powersetCard 的两个参数。\n\n相关练习：[取补集得到对称项](../binomial/4)。"

Statement (s : Finset ℕ) (k : ℕ) : (s.powersetCard k).card = s.card.choose k := by
  Hint "powersetCard k s 枚举 s 的所有 k 元子集。输入 `exact Finset.card_powersetCard k s`。"
  Hint (hidden := true) "使用 Finset.card_powersetCard k s。"
  exact Finset.card_powersetCard k s

Conclusion "组合数在这里计算一个可以枚举的集合。"

/-- 固定大小的一层子集，其基数是一个二项式系数。 -/
TheoremDoc Finset.card_powersetCard as "Finset.card_powersetCard" in "组合计数"
NewTheorem Finset.card_powersetCard

/-- 按给定大小枚举一个有限集合的子集。 -/
DefinitionDoc Finset.powersetCard as "Finset.powersetCard" in "有限集合与计数"
NewDefinition Finset.powersetCard
