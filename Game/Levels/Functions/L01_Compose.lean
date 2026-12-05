import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 1
Title "在一点计算复合"
Introduction "转运网络由两个站点组成：f 负责第一程，g 负责第二程。货物 n 要依次通过两站。\n\n符号 `g ∘ f` 表示先应用 f，再应用 g。Lean 中函数应用写作 `f n`，外层再套一个函数就是 `g (f n)`。"

Statement (f g : Nat → Nat) (n : Nat) : (g ∘ f) n = g (f n) := by
  Hint "按 `∘` 的定义展开左侧，先计算哪一个函数？"
  Hint (hidden := true) "两边按定义相同，试试 `rfl`。"
  rfl

Conclusion "复合函数的运算次序得到确认。注意记号从右往左读，而实际运输顺序是 f 后 g；这将在后面的矩阵乘法中再次出现。"

NewTactic rfl
