import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 7
Title "把环同态降到商环"
Introduction "神殿有一个环同态 f，将原环 R 的记录送往 S。工程师希望先取商再计算 f，但必须保证被忽略的差异不会改变输出。\n\n`kills` 说明 I 中的每个元素都被 f 映为零，因此同一商类的代表元有相同的像。`Ideal.Quotient.lift` 利用这份证明构造商环上的同态。"

Statement {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (f : R →+* S) (kills : ∀ x ∈ I, f x = 0) (a : R) : Ideal.Quotient.lift I f kills (Ideal.Quotient.mk I a) = f a := by
  Hint "左边先将 a 送入商类，再用 lift 求值。查看 lift 在明确代表元上的计算规则。"
  Hint (hidden := true) "试用 `rfl`，两个取值按定义相同。"
  rfl

Conclusion "降到商环的同态在商类上的取值由任一代表元的 f 值决定。`kills` 是构造良好定义映射的前提，不是额外的数值参数。"

/-- 降到商环的映射在代表元上与原映射一致。 -/
TheoremDoc Ideal.Quotient.lift_mk as "Ideal.Quotient.lift_mk" in "环与商环"
NewTheorem Ideal.Quotient.lift_mk

/-- 原环同态在理想上为零时，沿商映射得到一个新同态。 -/
DefinitionDoc Ideal.Quotient.lift as "Ideal.Quotient.lift" in "群与环"
NewDefinition Ideal.Quotient.lift
