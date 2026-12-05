import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 3
Title "计算两个余类是否相等"
Introduction "两份环元素记录 a、b 的写法不同，守门人想判断它们是否表示同一个商类。\n\n在商环中，两者相等当且仅当差 a-b 属于被忽略的理想 I。这是整数同余判等在一般交换环中的对应形式。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (a b : R) : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ a-b ∈ I := by
  Hint "将两个商类的相等理解为它们的差等于零，再联系上一关的零类判据。"
  Hint (hidden := true) "`exact Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b`。"
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b

Conclusion "你可以通过原环中的差检查商类相等。更换代表元时，只要差属于理想，就不会改变商环中的信息。"

/-- 代表元的差属于理想当且仅当两者的商类相同。 -/
TheoremDoc Ideal.Quotient.mk_eq_mk_iff_sub_mem as "Ideal.Quotient.mk_eq_mk_iff_sub_mem" in "环与商环"
NewTheorem Ideal.Quotient.mk_eq_mk_iff_sub_mem
