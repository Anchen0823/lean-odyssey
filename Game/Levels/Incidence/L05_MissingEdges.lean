import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 5
Title "已有与缺失的关联"
Introduction "站点的维修表为每个小组同时记录可用工位与不可用工位。档案员希望核验两张表是否合起来覆盖全部候选编号。\n\n将度数写成指示函数的有限和：有关系记 1，无关系记 0。对于每个候选工位，两种互补情况的指示值之和恰好为 1。"

Statement {α β : Type*} [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (a : α) : degree R a + degree (fun x y => ¬R x y) a = Fintype.card β := by
  Hint "用 `simp only [degree,Finset.card_filter]` 展开度数，再用 `rw [← Finset.sum_add_distrib]` 合并两个和。"
  Hint (hidden := true) "使用 `Finset.sum_congr rfl` 逐点验证，按 `R a b` 的真假分类，最后化简常数 1 的有限和。"
  simp only [degree,Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : β, 1 := by apply Finset.sum_congr rfl; intro b _; by_cases h : R a b <;> simp [h]
    _ = _ := by simp

Conclusion "已有关系与缺失关系构成互补划分，因此两个度数之和等于候选工位数。这个结论也可以用集合补集的计数来理解。"

/-- 满足判定条件与不满足条件的两部分构成全部。 -/
TheoremDoc Finset.card_filter_add_card_filter_not as "Finset.card_filter_add_card_filter_not" in "有限和与计数"

/-- 把筛选得到的元素数表示成指示值的有限和。 -/
TheoremDoc Finset.card_filter as "Finset.card_filter" in "有限和与计数"
NewTheorem Finset.card_filter_add_card_filter_not Finset.card_filter
