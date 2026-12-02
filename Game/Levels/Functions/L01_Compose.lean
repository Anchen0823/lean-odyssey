import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 1
Title "在一点计算复合"
Introduction "按顺序计算复合函数的值。"

Statement (f g : Nat → Nat) (n : Nat) : (g ∘ f) n = g (f n) := by
  Hint "先做内层函数，随后把结果交给外层函数。"
  Hint (hidden := true) "试着按定义展开符号 ∘，再使用 rfl。"
  rfl

Conclusion "复合只是规定运算次序，因此这一步可以按定义完成。"

NewTactic rfl
