import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 5
Title "乘法与代表元的选择"
Introduction "两个输入都更换代表元后，证明乘积仍表示原来的商类。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (a b c d : R) (hab : a-b ∈ I) (hcd : c-d ∈ I) : Ideal.Quotient.mk I (a*c) = Ideal.Quotient.mk I (b*d) := by
  Hint "先把两个差条件译成商环等式，再分别改写乘积的两项。"
  Hint (hidden := true) "两次 map_mul 后，分别对两个因子应用商类等式。"
  have left := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b).mpr hab
  have right := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) c d).mpr hcd
  rw [map_mul, map_mul, left, right]

Conclusion "商环的乘法可以在任意代表元上计算。"
