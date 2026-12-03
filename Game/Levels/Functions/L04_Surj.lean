import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 4
Title "为给定的值找原像"
Introduction "将满射条件应用到指定值 y。"

Statement (f : Nat → Nat) (hf : Function.Surjective f) (y : Nat) : ∃ x, f x = y := by
  Hint "满射性的最外层是针对输出值的全称量词。"
  Hint (hidden := true) "写出 hf y，再与目标的存在类型比较。"
  exact hf y

Conclusion "满射假设会交出原像和它符合要求的证明。"

/-- 满射：每个输出值都有原像。 -/
DefinitionDoc Function.Surjective as "Surjective" in "函数与等价"
NewDefinition Function.Surjective
