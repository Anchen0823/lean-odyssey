import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 5
Title "乘法与代表元的选择"
Introduction "守门人准备对两个商类做乘法，但两份记录都更换了代表元：a 换成 b，c 换成 d。\n\n题面给出两个差属于理想的证据。先分别将它们译成商类相等，再利用商映射保持乘法，证明两份乘积记录一致。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (a b c d : R) (hab : a-b ∈ I) (hcd : c-d ∈ I) : Ideal.Quotient.mk I (a*c) = Ideal.Quotient.mk I (b*d) := by
  Hint "分别用 `Ideal.Quotient.mk_eq_mk_iff_sub_mem` 的 `.mpr` 方向取得两个商类等式。"
  Hint (hidden := true) "两边用 `map_mul` 展开后，按取得的两个等式分别改写两个因子。"
  have left := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b).mpr hab
  have right := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) c d).mpr hcd
  rw [map_mul, map_mul, left, right]

Conclusion "乘法结果与代表元的选择无关，因此商环乘法是良好定义的。这里先证明两个因子各自的商类相等，再组合成整体等式。"
