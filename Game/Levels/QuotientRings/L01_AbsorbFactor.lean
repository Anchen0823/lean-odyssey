import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 1
Title "理想吸收外部因子"
Introduction "已知 x 落在理想中，使用一个任意环元素左乘它。\n\n相关练习：[复合同态的核](../groupmaps/7)、[两条余数约束的必要条件](../congruences/7)。"

Statement {R : Type*} [CommRing R] (I : Ideal R) (x r : R) (hx : x ∈ I) : r*x ∈ I := by
  Hint "理想的吸收性允许 r 取遍整个环。输入 `exact I.mul_mem_left r hx`。"
  Hint (hidden := true) "I.mul_mem_left r 接受 hx 作为最后一个前提。"
  exact I.mul_mem_left r hx

Conclusion "吸收性让我们能在商环中替换乘法的代表元。"

/-- 理想包含一个元素时，也包含任意环元素与它的乘积。 -/
TheoremDoc Ideal.mul_mem_left as "Ideal.mul_mem_left" in "环与商环"
NewTheorem Ideal.mul_mem_left

/-- 在加法下封闭，并吸收来自环的乘法因子的理想。 -/
DefinitionDoc Ideal as "Ideal" in "群与环"
NewDefinition Ideal
