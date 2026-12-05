import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 7
Title "行求和与列求和"
Introduction "交换求和次序，证明从两端计算总关联数会得到同一自然数。\n\n相关练习：[把度数之和写成零一矩阵的和](../incidence/6)。"

Statement {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] : (∑ a, degree R a) = ∑ b, degree (fun b a => R a b) b := by
  Hint "左右两式分别是矩阵的行和与列和。输入 `simp only [degree, Finset.card_filter]`。"
  Hint (hidden := true) "把度数变为有限求和，再用 Finset.sum_comm。"
  simp only [degree, Finset.card_filter]
  Hint (strict := true) "这一步可用 `Finset.sum_comm`。交换两个有限求和的顺序。输入 `exact Finset.sum_comm`。"
  exact Finset.sum_comm

Conclusion "双计数把两侧的局部统计连接起来。"

/-- 按行求总度数等于按列求总度数。 -/
theorem OdysseyIncidence.flip_total {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] : (∑ a, degree R a) = ∑ b, degree (fun b a => R a b) b :=
  MyGame.Incidence.level7 R

/-- 按行求总度数等于按列求总度数。 -/
TheoremDoc OdysseyIncidence.flip_total as "OdysseyIncidence.flip_total" in "有限和与计数"

/-- 交换两个有限求和的顺序。 -/
TheoremDoc Finset.sum_comm as "Finset.sum_comm" in "有限和与计数"
NewTheorem OdysseyIncidence.flip_total Finset.sum_comm
