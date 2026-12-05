import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 8
Title "交并吸收"
Introduction "档案员把海域 s 与 t 合并，却又要求船只只能在原来的 s 中通行。这项额外的合并操作会不会改变最终通航区域？\n\n目标 `s ∩ (s ∪ t) = s` 称为吸收律。先将集合等式转成成员关系，再观察两个方向需要的证据是否一样。"

Statement (s t : Set ℕ) : s ∩ (s ∪ t) = s := by
  Hint "使用外延性。正向有两份条件，目标只需要第一份；反向只有 s 的成员证明，需要补出另一份条件。"
  Hint (hidden := true) "正向使用 `h.1`；反向由 `Or.inl h` 构造并集成员，再与 h 配成一对。"
  ext x
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, Or.inl h⟩

Conclusion "档案恢复一致：已经属于 s 的位置当然属于 s ∪ t，所以额外的交集条件并没有缩小范围。你现在可以用逻辑而非图形直觉解释集合恒等式。"
