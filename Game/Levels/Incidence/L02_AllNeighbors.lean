import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 2
Title "全关联时的度数"
Introduction "另一座站点允许某个小组使用所有右侧工位。现在关系对所有配对都为 True。\n\n过滤不会删除任何元素，所以固定左侧对象的邻居集合就是整个有限右侧类型。"

Statement {α β : Type*} [Fintype β] (a : α) : degree (fun (_ : α) (_ : β) => True) a = Fintype.card β := by
  Hint "与上一关相反，这次过滤后保留 `Finset.univ` 的每个元素。"
  Hint (hidden := true) "试用 `simp [degree]`。"
  simp [degree]

Conclusion "全关联时，度数等于右侧类型的基数，这是一个固定左侧对象能够拥有的最大度数。"
