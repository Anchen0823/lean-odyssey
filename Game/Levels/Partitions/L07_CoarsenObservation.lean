import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 7
Title "后处理使划分变粗"
Introduction "转运记录又经过一次后处理 g。档案员想知道，原本已经无法区分的两个输入，能否仅靠这次后处理重新分开。\n\n`Setoid.ker f ≤ Setoid.ker (g ∘ f)` 表示前一种等价关系包含于后一种。只要 f x=f y，对两边应用同一个 g 仍得到相等结果。"

Statement {α β γ : Type*} (f : α → β) (g : β → γ) : Setoid.ker f ≤ Setoid.ker (g ∘ f) := by
  Hint "用 `intro x y h`，将关系的包含展开成对任意一对相关元素的蕴含。"
  Hint (hidden := true) "`exact congrArg g h`。"
  intro x y h
  exact congrArg g h

Conclusion "后处理不会拆开已经合并的纤维，只可能保持原有划分或进一步合并它。这是理解信息损失的基本原则。"
