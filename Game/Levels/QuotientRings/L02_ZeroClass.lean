import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 2
Title "哪些元素变为零"
Introduction "将商映射的零类和理想 I 的成员关系相互翻译。\n\n相关练习：[理想吸收外部因子](../quotientrings/1)。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (a : R) : Ideal.Quotient.mk I a = 0 ↔ a ∈ I := by
  Hint "商去 I 就是让 I 的全部元素成为零。输入 `exact Ideal.Quotient.eq_zero_iff_mem`。"
  Hint (hidden := true) "Ideal.Quotient.eq_zero_iff_mem 正好连接目标的两侧。"
  exact Ideal.Quotient.eq_zero_iff_mem

Conclusion "零类包含的所有代表元正好构成这个理想。"

/-- 商映射的像等于零当且仅当代表元属于理想。 -/
TheoremDoc Ideal.Quotient.eq_zero_iff_mem as "Ideal.Quotient.eq_zero_iff_mem" in "环与商环"
NewTheorem Ideal.Quotient.eq_zero_iff_mem

/-- 把原环元素送到它的商类。 -/
DefinitionDoc Ideal.Quotient.mk as "Ideal.Quotient.mk" in "群与环"
NewDefinition Ideal.Quotient.mk
