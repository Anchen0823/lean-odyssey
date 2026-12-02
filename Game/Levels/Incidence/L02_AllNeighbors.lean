import Game.Metadata
import OdysseyCounting

open Odyssey

World "Incidence"
Level 2
Title "全关联时的度数"
Introduction "若每个右侧对象都关联，计算一个左侧对象的度数。"

Statement {α β : Type*} [Fintype β] (a : α) : degree (fun (_ : α) (_ : β) => True) a = Fintype.card β := by
  Hint "此处任何右侧对象都不会被过滤。"
  Hint (hidden := true) "保留 Finset.univ 中的所有点。"
  simp [degree]

Conclusion "完全关联给出单个度数的最大可能值。"
