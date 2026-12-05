import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 4
Title "为给定的值找原像"
Introduction "管理员现在关心另一件事：任意指定一个目的编号 y，是否都有货物能够抵达那里？\n\n`Function.Surjective f` 表示 f 是满射，定义为 `∀ y, ∃ x, f x = y`。已知 f 满射，这关只需把这一全称规则用到指定的 y。"

Statement (f : Nat → Nat) (hf : Function.Surjective f) (y : Nat) : ∃ x, f x = y := by
  Hint "目标是一个存在命题，而 hf 对每个输出都提供这样的命题。需要将它用在哪个输出上？"
  Hint (hidden := true) "`hf y` 的类型与目标一致，可直接 `exact hf y`。"
  exact hf y

Conclusion "满射提供的是原像见证，而不是输入的唯一性。它和单射解决的是两种不同的问题。"

/-- 满射：每个输出值都有原像。 -/
DefinitionDoc Function.Surjective as "Surjective" in "函数与等价"
NewDefinition Function.Surjective
