import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 7
Title "满射恢复输出集合"
Introduction "为缺少的反向包含找出输入来源，从而恢复集合等式。"

Statement (f : Nat → Int) (hf : Function.Surjective f) (t : Set Int) : f '' (f ⁻¹' t) = t := by
  Hint "正向同上一关；反向把当前输出 y 交给满射条件。"
  Hint (hidden := true) "若 hf y 给出 x 和 f x = y，就可以把这个 x 作为见证。"
  ext y
  constructor
  · intro h
    rcases h with ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    rcases hf y with ⟨x, rfl⟩
    exact ⟨x, hy, rfl⟩

Conclusion "满射使每个所需的输出都有一个可用见证。"
