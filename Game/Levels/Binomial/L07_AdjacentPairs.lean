import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 7
Title "计算无序二元组数"
Introduction "从固定大小的子集数推出无序对公式，解释分母 2 所对应的对称性。\n\n相关练习：[双计数一个带标记的成员](../binomial/6)。"

Statement (s : Finset ℕ) : (s.powersetCard 2).card = s.card * (s.card - 1) / 2 := by
  Hint "先转成 s.card.choose 2，再使用选两人的公式。输入 `rw [Finset.card_powersetCard, Nat.choose_two_right]`。"
  Hint (hidden := true) "Nat.choose_two_right 需要传入全集大小，而不是集合本身。"
  rw [Finset.card_powersetCard, Nat.choose_two_right]

Conclusion "每个无序对可以按两种次序列出。"

/-- 二元子集数等于有序互异对数的一半。 -/
TheoremDoc Nat.choose_two_right as "Nat.choose_two_right" in "组合计数"
NewTheorem Nat.choose_two_right
