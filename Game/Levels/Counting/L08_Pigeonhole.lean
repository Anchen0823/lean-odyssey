import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 8
Title "挑战：目标集合装不下"
Introduction "港口只剩下 t 中列出的泊位，而等待停靠的船只编号组成集合 s。调度方案 f 将每艘船送到一个合法泊位，但泊位比船只少。\n\n这是抽屉原理的独立挑战。根据题面中的包含关系与严格基数不等式，证明 f 不可能是单射。"

Statement (s t : Finset Nat) (f : Nat → Nat) (inside : s.image f ⊆ t) (small : t.card < s.card) : ¬ Function.Injective f := by
  intro hf
  have bound := Finset.card_le_card inside
  rw [Finset.card_image_of_injective s hf] at bound
  omega

Conclusion "如果 f 单射，像集就有 s 那么多元素；但它被包含在更小的 t 中，产生矛盾。抽屉原理将容量不足转化为必然发生的碰撞。"

/-- 子集的基数不大于外层有限集合。 -/
TheoremDoc Finset.card_le_card as "Finset.card_le_card" in "组合计数"
NewTheorem Finset.card_le_card
