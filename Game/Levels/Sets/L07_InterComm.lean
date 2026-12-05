import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 7
Title "交换交集两边"
Introduction "绘图师先后叠放两张透明海图，发现调换它们的上下顺序似乎不会改变重叠区域。他需要一份适用于任意两张图的证明。\n\n用 `ext x` 将集合等式化成任意 x 在两边的成员等价，再像逻辑之森第 2 关那样交换合取的两个条件。"

Statement (s t : Set ℕ) : s ∩ t = t ∩ s := by
  Hint "先用 `ext x`，再用 `constructor`。观察两个方向的成员条件分别是什么。"
  Hint (hidden := true) "每一支引入假设 h 后，都能用 `exact ⟨h.2, h.1⟩` 交换两项。"
  ext x
  constructor
  · intro h
    exact ⟨h.2, h.1⟩
  · intro h
    exact ⟨h.2, h.1⟩

Conclusion "两张海图的共同区域相同。外延性让抽象集合等式变成逐元素的逻辑等价；证明两个方向时可以重复利用同一个逻辑结构。"
