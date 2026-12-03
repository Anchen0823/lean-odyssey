import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 2
Title "使用单射条件"
Introduction "用单射性把输出相等带回输入相等。\n\n`hf : Function.Injective f` 表示给 hf 一条输出相等的证据，就能得到输入相等。函数应用写成 `hf h`，空格右边放证据，Lean 可以从证据推断比较的是哪两个输入。\n\n相关练习：[在一点计算复合](../functions/1)。"

Statement (f : Nat → Nat) (hf : Function.Injective f) (x y : Nat) (h : f x = f y) : x = y := by
  Hint "把 hf 看成接受输出等式的函数。输入 `exact hf h`。"
  Hint (hidden := true) "只须把 h 交给 hf；x 与 y 可以由 Lean 推断。"
  exact hf h

Conclusion "单射让我们从相同的像恢复相同的原像。"

/-- 单射：像相同的两个输入必相同。 -/
DefinitionDoc Function.Injective as "Injective" in "函数与等价"
NewDefinition Function.Injective
