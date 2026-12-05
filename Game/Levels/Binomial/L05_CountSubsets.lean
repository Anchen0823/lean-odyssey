import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 5
Title "用有限集合实现按大小计数"
Introduction "守门人不再只告诉你钥匙数量，而是交给你一份具体有限集合 s。现在需要统计其中所有大小恰为 k 的子集。\n\n`s.powersetCard k` 是由 s 的全部 k 元子集组成的有限集合；外层 `.card` 才是在数这些子集有多少个。"

Statement (s : Finset ℕ) (k : ℕ) : (s.powersetCard k).card = s.card.choose k := by
  Hint "区分 s.card（钥匙数量）与 (s.powersetCard k).card（选择方案数量）。"
  Hint (hidden := true) "`exact Finset.card_powersetCard k s`。"
  exact Finset.card_powersetCard k s

Conclusion "你把抽象的组合数与实际可枚举的对象联系起来。以后遇到固定大小的子集计数，可以先将它改写为组合数，再使用数值定理。"

/-- 固定大小的一层子集，其基数是一个二项式系数。 -/
TheoremDoc Finset.card_powersetCard as "Finset.card_powersetCard" in "组合计数"
NewTheorem Finset.card_powersetCard

/-- 按给定大小枚举一个有限集合的子集。 -/
DefinitionDoc Finset.powersetCard as "Finset.powersetCard" in "有限集合与计数"
NewDefinition Finset.powersetCard
