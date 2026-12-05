import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 3
Title "单射的复合"
Introduction "两座转运站都保证不同编号不会混淆。管理员希望确认，经过两站之后仍然可以从相同的最终编号断定原编号相同。\n\n先展开单射目标，引入两个输入及它们的复合输出等式。接着沿转运路线逆向处理等式。"

Statement (f g : Nat → Nat) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  Hint "用 `intro x y h` 展开单射性。此时 h 是复合后的输出等式。"
  Hint (hidden := true) "`hg h` 给出 f x = f y，再把这份等式交给 hf。"
  intro x y h
  exact hf (hg h)

Conclusion "复合仍是单射。求值时先 f 后 g，而利用单射从输出回到输入时先消去 g，再消去 f。"
