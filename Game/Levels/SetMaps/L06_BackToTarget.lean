import Game.Metadata
import Mathlib.Data.Set.Image

World "SetMaps"
Level 6
Title "先拉回再送出"
Introduction "没有关于 f 的额外条件时，推导一个总是成立的包含方向。\n\n相关练习：[把包含关系移到另一侧](../setmaps/5)。"

Statement (f : Nat → Int) (t : Set Int) : f '' (f ⁻¹' t) ⊆ t := by
  Hint "打开像集见证后，它在原像中的成员资格正好提供目标。输入 `intro y hy`。"
  Hint (hidden := true) "将等式的模式写为 rfl，会把输出变量替换为 f x。"
  intro y hy
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {hy} with ⟨x, hx, rfl⟩`。"
  rcases hy with ⟨x, hx, rfl⟩
  Hint (strict := true) "对照左栏与目标。`{hx}` 的类型正好是要交出的结论。输入 `exact {hx}`。"
  exact hx

Conclusion "没有原像的输出值会在往返过程中消失，所以一般只能得到包含。"
