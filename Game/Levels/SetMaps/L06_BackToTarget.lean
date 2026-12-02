import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 6
Title "先拉回再送出"
Introduction "没有关于 f 的额外条件时，推导一个总是成立的包含方向。"

Statement (f : Nat → Int) (t : Set Int) : f '' (f ⁻¹' t) ⊆ t := by
  Hint "打开像集见证后，它在原像中的成员资格正好提供目标。"
  Hint (hidden := true) "将等式的模式写为 rfl，会把输出变量替换为 f x。"
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact hx

Conclusion "没有原像的输出值会在往返过程中消失，所以一般只能得到包含。"
