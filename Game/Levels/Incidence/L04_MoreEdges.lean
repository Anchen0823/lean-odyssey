import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 4
Title "增加关联只会增加度数"
Introduction "给定两个右侧候选集相同的关系，第一种关系中的每条边也存在于第二种关系中。\n\n相关练习：[对角关系的度数](../incidence/3)。"

Statement {α β : Type*} [Fintype β] (R S : α → β → Prop) [∀ a b, Decidable (R a b)] [∀ a b, Decidable (S a b)] (h : ∀ a b, R a b → S a b) (a : α) : degree R a ≤ degree S a := by
  Hint "先证明邻居集合包含关系。输入 `apply Finset.card_le_card`。"
  Hint (hidden := true) "从 hb 中提取关系本身，再套用 h。"
  apply Finset.card_le_card
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro b hb`。"
  intro b hb
  Hint (strict := true) "这一步可用 `Finset.mem_univ`。有限类型中的每个对象都属于有限全集。"
  Hint (strict := true) (hidden := true) "输入 `exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a {b} (Finset.mem_filter.mp {hb}).2⟩`。"
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a b (Finset.mem_filter.mp hb).2⟩

Conclusion "这个局部结论同样控制总关联数的变化。"

/-- 有限类型中的每个对象都属于有限全集。 -/
TheoremDoc Finset.mem_univ as "Finset.mem_univ" in "有限集合"
NewTheorem Finset.mem_univ
