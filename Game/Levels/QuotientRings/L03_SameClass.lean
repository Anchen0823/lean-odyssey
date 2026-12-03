import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 3
Title "计算两个余类是否相等"
Introduction "把两个代表元的商类相等归结为差在理想中。\n\n相关练习：[哪些元素变为零](../quotientrings/2)。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (a b : R) : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ a-b ∈ I := by
  Hint "把商环中的等式改写成差为零，再读取差的原像。"
  Hint (hidden := true) "Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b 可直接使用。 输入 `exact Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b`。"
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b

Conclusion "可以自由更换代表元，只要两者相差一个理想元素。"

/-- 代表元的差属于理想当且仅当两者的商类相同。 -/
TheoremDoc Ideal.Quotient.mk_eq_mk_iff_sub_mem as "Ideal.Quotient.mk_eq_mk_iff_sub_mem" in "环与商环"
NewTheorem Ideal.Quotient.mk_eq_mk_iff_sub_mem
