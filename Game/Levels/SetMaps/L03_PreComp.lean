import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 3
Title "复合的原像"
Introduction "追踪从输出集合返回输入类型的顺序。\n\n相关练习：[原像保交](../setmaps/2)。"

Statement (f : Nat → Int) (g : Int → Nat) (s : Set Nat) : (g ∘ f) ⁻¹' s = f ⁻¹' (g ⁻¹' s) := by
  Hint "先通过 g 拉回 s，再通过 f 拉回所得集合。输入 `rfl`。"
  Hint (hidden := true) "右侧最里面的集合应为 g ⁻¹' s，它包含整数。"
  rfl

Conclusion "复合按先 f 后 g 求值，原像从输出端反向拉回。"
