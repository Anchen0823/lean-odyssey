import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 5
Title "把包含关系移到另一侧"
Introduction "在直接像和逆像之间转移子集问题。"

Statement (f : Nat → Int) (s : Set Nat) (t : Set Int) : f '' s ⊆ t ↔ s ⊆ f ⁻¹' t := by
  Hint "正向给包含假设提供一个像集见证；反向打开已有的见证。"
  Hint (hidden := true) "反向使用 rcases 将像集成员拆成输入、成员条件与等式。"
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · intro h y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact h hx

Conclusion "正向负责包装输入，反向负责拆开输出的来源。"
