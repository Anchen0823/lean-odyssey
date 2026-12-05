import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 2
Title "使用单射条件"
Introduction "两件货物在终点出现了相同的编号。管理员能否断定它们最初就是同一个编号？这取决于转运规则是否会把不同输入混在一起。\n\n`Function.Injective f` 表示 f 是单射：任意两个输入的输出相等，就能推出输入相等。这里 `hf` 正好提供了这条保证。"

Statement (f : Nat → Nat) (hf : Function.Injective f) (x y : Nat) (h : f x = f y) : x = y := by
  Hint "`hf` 可以接收 f x = f y 的证明并返回 x = y。现有的 h 正是它需要的参数。"
  Hint (hidden := true) "输入 `exact hf h`；输入 x、y 可由 Lean 从等式中推断。"
  exact hf h

Conclusion "单射不保证每个编号都能出现，但保证已经出现的编号不会来自两个不同输入。区分这两件事，对理解满射很重要。"

/-- 单射：像相同的两个输入必相同。 -/
DefinitionDoc Function.Injective as "Injective" in "函数与等价"
NewDefinition Function.Injective
