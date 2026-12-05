import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 3
Title "复合的原像"
Introduction "货物先通过 f，再通过 g。调度员只知道最终的目标区域 s，想反向查出哪些起始编号符合要求。\n\n先从 g 的输出拉回到 g 的输入，再从 f 的输出拉回到 f 的输入。检查左右两边成员条件展开后是否一致。"

Statement (f : Nat → Int) (g : Int → Nat) (s : Set Nat) : (g ∘ f) ⁻¹' s = f ⁻¹' (g ⁻¹' s) := by
  Hint "s 包含自然数，g 的输入是整数；右侧最内层的原像应当属于哪个类型？"
  Hint (hidden := true) "按定义展开后，两边都要求 `g (f n) ∈ s`。试用 `rfl`。"
  rfl

Conclusion "复合函数先 f 后 g，而原像运算从终点往回走：先 g 的原像，再 f 的原像。两边按定义相同。"
