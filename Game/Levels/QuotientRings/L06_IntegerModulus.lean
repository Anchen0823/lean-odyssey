import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 6
Title "主理想上的整数余类"
Introduction "用由单个整数生成的理想把差在理想中翻译成整除式。\n\n相关练习：[乘法与代表元的选择](../quotientrings/5)。"

Statement (m a b : ℤ) : Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) a = Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) b ↔ m ∣ a-b := by
  Hint "先用商类判等，再用主理想的整除判据。输入 `rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]`。"
  Hint (hidden := true) "Ideal.mem_span_singleton 将属于单生成理想解释为整除。"
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

Conclusion "普通整数同余是主理想商环中的相等。"

/-- 候选元素属于主理想，当且仅当生成元整除它。 -/
TheoremDoc Ideal.mem_span_singleton as "Ideal.mem_span_singleton" in "环与商环"

/-- 通过代表元之差是否属于理想判断商环元素相等。 -/
TheoremDoc Ideal.Quotient.eq as "Ideal.Quotient.eq" in "环与商环"
NewTheorem Ideal.mem_span_singleton Ideal.Quotient.eq
