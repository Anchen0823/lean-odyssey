import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 7
Title "计算无序二元组数"
Introduction "调度员需要从 s 中选两人结伴行动，不区分谁在前、谁在后。\n\n先把实际二元子集的数量改写成选择数，再使用选二公式。分母 2 是因为同一无序对可以按两种不同顺序列出。"

Statement (s : Finset ℕ) : (s.powersetCard 2).card = s.card * (s.card - 1) / 2 := by
  Hint "用 `Finset.card_powersetCard` 将左边改写成 s.card.choose 2。"
  Hint (hidden := true) "再用 `Nat.choose_two_right`，可合成 `rw [Finset.card_powersetCard, Nat.choose_two_right]`。"
  rw [Finset.card_powersetCard, Nat.choose_two_right]

Conclusion "无序二元组数等于 n(n-1)/2。先建立与实际有限集合的联系，再使用组合公式，比直接在集合上做整数除法更清晰。"

/-- 二元子集数等于有序互异对数的一半。 -/
TheoremDoc Nat.choose_two_right as "Nat.choose_two_right" in "二项式计数"
NewTheorem Nat.choose_two_right
