import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 6
Title "把度数之和写成零一矩阵的和"
Introduction "把每条关联记成一个一，无关联记成零，用两个有限和计算左侧的总度数。\n\n相关练习：[已有与缺失的关联](../incidence/5)。"

Statement {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] : (∑ a, degree R a) = ∑ a, ∑ b, if R a b then 1 else 0 := by
  Hint "对固定的一行，过滤后的基数就是指示函数的和。输入 `simp only [degree,Finset.card_filter]`。"
  Hint (hidden := true) "使用 Finset.card_filter。"
  simp only [degree,Finset.card_filter]

Conclusion "同一矩阵也可以按列求和。"
