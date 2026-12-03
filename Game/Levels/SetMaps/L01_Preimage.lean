import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 1
Title "从输出端读原像"
Introduction "输入是自然数，输出是整数。判断原像与目标集合各自包含哪种元素。\n\n相关练习：[把两种性质配对](../functions/8)。"

Statement (f : Nat → Int) (t : Set Int) (n : Nat) : n ∈ f ⁻¹' t ↔ f n ∈ t := by
  Hint "原像的成员条件由函数值在目标集合中的归属决定。输入 `rfl`。"
  Hint (hidden := true) "直接按定义比较 n ∈ f ⁻¹' t 与 f n ∈ t。"
  rfl

Conclusion "原像是在输入类型上拉回一个条件。"
