import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 2
Title "原像保交"
Introduction "把同一个函数值所满足的两个条件拆开。"

Statement (f : Nat → Int) (s t : Set Int) : f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t := by
  Hint "从一个任意输入 n 出发，两侧都要求 f n 同时属于 s 和 t。"
  Hint (hidden := true) "先用 ext n 把集合等式化为逐点等价；成员假设 h 的 h.1 和 h.2 分别给出两个条件。"
  ext n
  constructor
  · intro h
    exact ⟨h.1, h.2⟩
  · intro h
    exact ⟨h.1, h.2⟩

Conclusion "同一点的两个条件可以逐项拉回。"
