import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 7
Title "把环同态降到商环"
Introduction "解释同态在 I 上为零如何让它沿商映射分解，再在代表元上计算。\n\n相关练习：[主理想上的整数余类](../quotientrings/6)。"

Statement {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (f : R →+* S) (kills : ∀ x ∈ I, f x = 0) (a : R) : Ideal.Quotient.lift I f kills (Ideal.Quotient.mk I a) = f a := by
  Hint "lift 从商类中读取代表元，kills 保证读出的值一致。输入 `rfl`。"
  Hint (hidden := true) "用 rfl 检查 lift 在一个明确代表元上的计算规则。"
  rfl

Conclusion "降下来的同态把每个余类送到其任何代表元的像。"

/-- 降到商环的映射在代表元上与原映射一致。 -/
TheoremDoc Ideal.Quotient.lift_mk as "Ideal.Quotient.lift_mk" in "环与商环"
NewTheorem Ideal.Quotient.lift_mk

/-- 原环同态在理想上为零时，沿商映射得到一个新同态。 -/
DefinitionDoc Ideal.Quotient.lift as "Ideal.Quotient.lift" in "群与环"
NewDefinition Ideal.Quotient.lift
