import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 7
Title "映射什么时候保留个数"
Introduction "区分任意映射造成的计数上界和单射带来的等式。\n\n相关练习：[没有重复时直接相加](../counting/6)、[使用单射条件](../functions/2)。"

Statement (s : Finset Nat) (f : Nat → Nat) : (s.image f).card ≤ s.card ∧ (Function.Injective f → (s.image f).card = s.card) := by
  Hint "不同输入可以有相同输出；若 f 单射，合并就不会发生。输入 `constructor`。"
  Hint (hidden := true) "第一项用 Finset.card_image_le；第二项使用 Finset.card_image_of_injective。"
  constructor
  ·
    Hint (strict := true) "这一步可用 `Finset.card_image_le`。像集合的基数不超过输入集合的基数。输入 `exact Finset.card_image_le`。"
    exact Finset.card_image_le
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hf`。"
    intro hf
    Hint (strict := true) "这一步可用 `Finset.card_image_of_injective`。若 f 单射，像集合与原集合基数相同。输入 `exact Finset.card_image_of_injective s {hf}`。"
    exact Finset.card_image_of_injective s hf

Conclusion "判断映射是否丢失计数，要检查它在所考虑的输入上有没有碰撞。"

/-- 像集合的基数不超过输入集合的基数。 -/
TheoremDoc Finset.card_image_le as "Finset.card_image_le" in "组合计数"
/-- 若 f 单射，像集合与原集合基数相同。 -/
TheoremDoc Finset.card_image_of_injective as "Finset.card_image_of_injective" in "组合计数"
NewTheorem Finset.card_image_le Finset.card_image_of_injective
