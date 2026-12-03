import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 3
Title "单射的复合"
Introduction "证明两个单射复合后仍为单射。\n\n相关练习：[使用单射条件](../functions/2)。"

Statement (f g : Nat → Nat) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  Hint "从复合输出相等出发，先消去外层再消去内层。输入 `intro x y h`。"
  Hint (hidden := true) "用 hg h 消去 g，随后使用 hf。"
  intro x y h
  Hint (strict := true) "从 `hf` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact hf (hg {h})`。"
  exact hf (hg h)

Conclusion "处理等式时的消去顺序与求值顺序相反。"
