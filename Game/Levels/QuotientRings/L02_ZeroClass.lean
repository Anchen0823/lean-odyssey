import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 2
Title "哪些元素变为零"
Introduction "档案员把理想 I 中的元素全部视为零，由此建立商环 R ⧸ I。\n\n`Ideal.Quotient.mk I a` 是将原环元素 a 送入其商类的映射。目标问：这个商类为零，与 a 本身属于 I 是否等价？"

Statement {R : Type*} [CommRing R] (I : Ideal R) (a : R) : Ideal.Quotient.mk I a = 0 ↔ a ∈ I := by
  Hint "目标两边分别是商环等式与原环成员关系，寻找零类的成员判据。"
  Hint (hidden := true) "`exact Ideal.Quotient.eq_zero_iff_mem`。"
  exact Ideal.Quotient.eq_zero_iff_mem

Conclusion "商映射的零类恰好对应 I。不要把商类为零误读成原环元素本身为零；取商正是为了有意忽略理想内的差异。"

/-- 商映射的像等于零当且仅当代表元属于理想。 -/
TheoremDoc Ideal.Quotient.eq_zero_iff_mem as "Ideal.Quotient.eq_zero_iff_mem" in "环与商环"
NewTheorem Ideal.Quotient.eq_zero_iff_mem

/-- 把原环元素送到它的商类。 -/
DefinitionDoc Ideal.Quotient.mk as "Ideal.Quotient.mk" in "群与环"
NewDefinition Ideal.Quotient.mk
