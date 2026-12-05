import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 6
Title "把度数之和写成零一矩阵的和"
Introduction "档案员将所有小组与工位的关系排成一张零一矩阵：第 a 行、第 b 列在有关系时记 1，否则记 0。\n\n固定左侧对象 a 后，它的度数就是该行的所有元素之和。再将各行加起来，就得到全部关联的数量。"

Statement {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)] : (∑ a, degree R a) = ∑ a, ∑ b, if R a b then 1 else 0 := by
  Hint "将每个度数改写为过滤集合基数，再把基数写成指示函数的和。"
  Hint (hidden := true) "`simp only [degree,Finset.card_filter]`。"
  simp only [degree,Finset.card_filter]

Conclusion "关联关系可以用一张矩阵表示。行和记录左侧度数，列和则记录右侧度数；两者统计的是同一批关系。"
