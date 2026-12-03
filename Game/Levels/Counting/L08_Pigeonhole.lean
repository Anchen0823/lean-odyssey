import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 8
Title "挑战：目标集合装不下"
Introduction "独立使用基数比较证明从较大集合映入较小集合时函数不可能单射。\n\n命题谈的是所有这样的函数；题面只给出两个集合的大小关系。 需要回看相关练习时，可打开[映射什么时候保留个数](../counting/7)。"

Statement (s t : Finset Nat) (f : Nat → Nat) (inside : s.image f ⊆ t) (small : t.card < s.card) : ¬ Function.Injective f := by
  intro hf
  have bound := Finset.card_le_card inside
  rw [Finset.card_image_of_injective s hf] at bound
  omega

Conclusion "单射会保留像集大小，目标集合却容纳不下这么多不同元素。"

/-- 子集的基数不大于外层有限集合。 -/
TheoremDoc Finset.card_le_card as "Finset.card_le_card" in "组合计数"
NewTheorem Finset.card_le_card
