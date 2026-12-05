import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 4
Title "增加关联只会增加度数"
Introduction "调度员扩大了小组可以使用的工位范围，从规则 R 改为规则 S，并保证原先的每条关联仍然有效。\n\n假设 h 是关系的逐点包含。把它转成过滤后邻居集合的包含，便可使用有限集合基数的单调性。"

Statement {α β : Type*} [Fintype β] (R S : α → β → Prop) [∀ a b, Decidable (R a b)] [∀ a b, Decidable (S a b)] (h : ∀ a b, R a b → S a b) (a : α) : degree R a ≤ degree S a := by
  Hint "用 `apply Finset.card_le_card`，再引入原邻居 b 与成员证明 hb。"
  Hint (hidden := true) "通过 `(Finset.mem_filter.mp hb).2` 取出 R a b，用 h 转为 S a b，再用 `Finset.mem_filter.mpr` 构造新成员。"
  apply Finset.card_le_card
  intro b hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a b (Finset.mem_filter.mp hb).2⟩

Conclusion "增加允许的关联不会降低任何左侧对象的度数。这个结论不需要知道新增了多少条边。"

/-- 有限类型中的每个对象都属于有限全集。 -/
TheoremDoc Finset.mem_univ as "Finset.mem_univ" in "有限集合"
NewTheorem Finset.mem_univ
