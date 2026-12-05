import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 1
Title "在一点计算复合"
Introduction "按顺序计算复合函数的值。\n\n`(g ∘ f) n` 表示先算 f n，再把结果交给 g。遇到按定义计算后两边相同的等式，可单独输入 `rfl`。\n\n相关练习：[交并吸收](../sets/8)。"

Statement (f g : Nat → Nat) (n : Nat) : (g ∘ f) n = g (f n) := by
  Hint "先做内层函数，随后把结果交给外层函数。输入 `rfl`。"
  Hint (hidden := true) "试着按定义展开符号 ∘，再使用 rfl。"
  rfl

Conclusion "复合只是规定运算次序，因此这一步可以按定义完成。"

NewTactic rfl
