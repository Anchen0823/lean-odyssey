import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 1
Title "理想吸收外部因子"
Introduction "神殿的档案采用环 R 中的元素记录运算，并选定一个理想 I，作为将来需要忽略的那部分差异。\n\n理想对加法和加法逆元封闭，还能吸收任意环元素的乘法：如果 x ∈ I，那么任意 r ∈ R 与 x 的乘积都在 I 中。题面用的是交换环。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (x r : R) (hx : x ∈ I) : r*x ∈ I := by
  Hint "r 不需要属于 I。查找理想对任意环元素左乘的封闭定理。"
  Hint (hidden := true) "`exact I.mul_mem_left r hx`。"
  exact I.mul_mem_left r hx

Conclusion "理想的吸收性比普通加法子群的封闭性更强。它保证改变代表元产生的乘法误差仍落在理想里，从而可以定义商环乘法。"

/-- 理想包含一个元素时，也包含任意环元素与它的乘积。 -/
TheoremDoc Ideal.mul_mem_left as "Ideal.mul_mem_left" in "环与商环"
NewTheorem Ideal.mul_mem_left

/-- 在加法下封闭，并吸收来自环的乘法因子的理想。 -/
DefinitionDoc Ideal as "Ideal" in "群与环"
NewDefinition Ideal
