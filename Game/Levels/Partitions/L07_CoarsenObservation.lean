import Game.Metadata
import Mathlib.Order.Setoid.Partition

World "Partitions"
Level 7
Title "后处理使划分变粗"
Introduction "原本同一输出的两个输入经过后处理仍然相同。用关系的包含写出这个结论。\n\n相关练习：[把函数纤维读成块](../partitions/6)。"

Statement {α β γ : Type*} (f : α → β) (g : β → γ) : Setoid.ker f ≤ Setoid.ker (g ∘ f) := by
  Hint "关系包含意味着任取原关系中的一对点。输入 `intro x y h`。"
  Hint (hidden := true) "用 congrArg g 映射两个输出的等式。"
  intro x y h
  Hint (strict := true) "这一步可用 `congrArg`。将同一函数作用于等式的两侧。输入 `exact congrArg g {h}`。"
  exact congrArg g h

Conclusion "观测结果的后处理无法拆开原先的同一纤维。"
