import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 4
Title "增加关联只会增加度数"
Introduction "给定两个右侧候选集相同的关系，第一种关系中的每条边也存在于第二种关系中。"

Statement {α β : Type*} [Fintype β] (R S : α → β → Prop) [∀ a b, Decidable (R a b)] [∀ a b, Decidable (S a b)] (h : ∀ a b, R a b → S a b) (a : α) : degree R a ≤ degree S a := by
  Hint "先证明邻居集合包含关系。"
  Hint (hidden := true) "从 hb 中提取关系本身，再套用 h。"
  apply Finset.card_le_card
  intro b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a b (Finset.mem_filter.mp hb).2⟩

Conclusion "这个局部结论同样控制总关联数的变化。"

/-- 有限类型中的每个对象都属于有限全集。 -/
TheoremDoc Finset.mem_univ as "Finset.mem_univ" in "有限集合"
NewTheorem Finset.mem_univ
