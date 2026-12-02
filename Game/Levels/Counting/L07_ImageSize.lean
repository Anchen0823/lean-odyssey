import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 7
Title "映射什么时候保留个数"
Introduction "区分任意映射造成的计数上界和单射带来的等式。"

Statement (s : Finset Nat) (f : Nat → Nat) : (s.image f).card ≤ s.card ∧ (Function.Injective f → (s.image f).card = s.card) := by
  Hint "不同输入可以有相同输出；若 f 单射，合并就不会发生。"
  Hint (hidden := true) "第一项用 Finset.card_image_le；第二项使用 Finset.card_image_of_injective。"
  constructor
  · exact Finset.card_image_le
  · intro hf
    exact Finset.card_image_of_injective s hf

Conclusion "判断映射是否丢失计数，要检查它在所考虑的输入上有没有碰撞。"

/-- 像集合的基数不超过输入集合的基数。 -/
TheoremDoc Finset.card_image_le as "Finset.card_image_le" in "组合计数"
/-- 若 f 单射，像集合与原集合基数相同。 -/
TheoremDoc Finset.card_image_of_injective as "Finset.card_image_of_injective" in "组合计数"
NewTheorem Finset.card_image_le Finset.card_image_of_injective
