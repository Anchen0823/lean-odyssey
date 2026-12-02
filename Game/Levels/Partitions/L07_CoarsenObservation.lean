import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 7
Title "后处理使划分变粗"
Introduction "原本同一输出的两个输入经过后处理仍然相同。用关系的包含写出这个结论。"

Statement {α β γ : Type*} (f : α → β) (g : β → γ) : Setoid.ker f ≤ Setoid.ker (g ∘ f) := by
  Hint "关系包含意味着任取原关系中的一对点。"
  Hint (hidden := true) "用 congrArg g 映射两个输出的等式。"
  intro x y h
  exact congrArg g h

Conclusion "观测结果的后处理无法拆开原先的同一纤维。"
