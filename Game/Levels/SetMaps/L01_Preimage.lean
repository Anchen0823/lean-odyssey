import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 1
Title "从输出端读原像"
Introduction "转运网络的终点有一片需要检查的区域 t。调度员想知道哪些起始编号会被送进这片区域。\n\n`f ⁻¹' t` 是 t 在 f 下的原像，包含所有满足 `f n ∈ t` 的输入 n。这里 f 从自然数映射到整数，因此原像中的元素是自然数，而 t 中的元素是整数。"

Statement (f : Nat → Int) (t : Set Int) (n : Nat) : n ∈ f ⁻¹' t ↔ f n ∈ t := by
  Hint "不要尝试寻找 f 的逆函数。直接展开原像的成员定义。"
  Hint (hidden := true) "两边按定义就是同一个命题，可以用 `rfl`。"
  rfl

Conclusion "原像把输出端的条件拉回到输入端。它不要求 f 有逆函数；任何函数都有原像运算。"
