import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 5
Title "已有与缺失的关联"
Introduction "对固定左侧点统计已有和缺失的所有关联。\n\n相关练习：[增加关联只会增加度数](../incidence/4)。"

Statement {α β : Type*} [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] (a : α) : degree R a + degree (fun x y => ¬R x y) a = Fintype.card β := by
  Hint "每一枚右侧标签恰好贡献一。输入 `simp only [degree,Finset.card_filter]`。"
  Hint (hidden := true) "把两个指示项相加，再分 R a b 的真假。"
  simp only [degree,Finset.card_filter]
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [← Finset.sum_add_distrib]`。"
  rw [← Finset.sum_add_distrib]
  Hint (strict := true) "沿等式链引入中间量。每一行右端是下一行左端，行末给出这一步成立的理由。"
  Hint (strict := true) (hidden := true) "这段等式链使用多行。在代码编辑模式中保留换行和缩进，输入：\n\n```lean\ncalc\n  _ = ∑ _ : β, 1 := by apply Finset.sum_congr rfl; intro b _; by_cases h : R a b <;> simp [h]\n  _ = _ := by simp\n```"
  calc
    _ = ∑ _ : β, 1 := by apply Finset.sum_congr rfl; intro b _; by_cases h : R a b <;> simp [h]
    _ = _ := by simp

Conclusion "缺失度数等于总候选数减去现有度数。"

/-- 满足判定条件与不满足条件的两部分构成全部。 -/
TheoremDoc Finset.card_filter_add_card_filter_not as "Finset.card_filter_add_card_filter_not" in "有限和与计数"

/-- 把筛选得到的元素数表示成指示值的有限和。 -/
TheoremDoc Finset.card_filter as "Finset.card_filter" in "有限和与计数"
NewTheorem Finset.card_filter_add_card_filter_not Finset.card_filter
