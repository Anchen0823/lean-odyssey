import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 7
Title "行求和与列求和"
Introduction "小组负责人按行统计各自使用了多少工位，工位负责人按列统计被多少小组使用。两张总账必须一致。\n\n将两边的度数都展开为零一矩阵的有限求和，再比较求和次序。"

Statement {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] : (∑ a, degree R a) = ∑ b, degree (fun b a => R a b) b := by
  Hint "先 `simp only [degree, Finset.card_filter]`，两侧就成为不同次序的二重有限和。"
  Hint (hidden := true) "`exact Finset.sum_comm`。"
  simp only [degree, Finset.card_filter]
  exact Finset.sum_comm

Conclusion "行统计与列统计都恰好计算每条关联一次。双计数通过改变统计顺序建立等式，并将在下一关给出容量限制。"

/-- 按行求总度数等于按列求总度数。 -/
theorem OdysseyIncidence.flip_total {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] : (∑ a, degree R a) = ∑ b, degree (fun b a => R a b) b :=
  MyGame.Incidence.level7 R

/-- 按行求总度数等于按列求总度数。 -/
TheoremDoc OdysseyIncidence.flip_total as "OdysseyIncidence.flip_total" in "有限和与计数"

/-- 交换两个有限求和的顺序。 -/
TheoremDoc Finset.sum_comm as "Finset.sum_comm" in "有限和与计数"
NewTheorem OdysseyIncidence.flip_total Finset.sum_comm
