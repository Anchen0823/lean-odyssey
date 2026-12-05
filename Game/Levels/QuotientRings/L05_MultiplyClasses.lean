import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 5
Title "乘法与代表元的选择"
Introduction "两个输入都更换代表元后，证明乘积仍表示原来的商类。\n\n相关练习：[加上理想元素保持商类](../quotientrings/4)。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (a b c d : R) (hab : a-b ∈ I) (hcd : c-d ∈ I) : Ideal.Quotient.mk I (a*c) = Ideal.Quotient.mk I (b*d) := by
  Hint "先把两个差条件译成商环等式，再分别改写乘积的两项。输入 `have left := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b).mpr hab`。"
  Hint (hidden := true) "两次 map_mul 后，分别对两个因子应用商类等式。"
  have left := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) a b).mpr hab
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have right := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) c d).mpr hcd`。"
  have right := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) c d).mpr hcd
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [map_mul, map_mul, {left}, {right}]`。"
  rw [map_mul, map_mul, left, right]

Conclusion "商环的乘法可以在任意代表元上计算。"
