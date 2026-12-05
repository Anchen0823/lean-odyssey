import Game.Metadata
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

World "QuotientRings"
Level 6
Title "主理想上的整数余类"
Introduction "矿洞的余数档案可以看成商环的一个具体例子。选定整数 m，将所有 m 的整数倍组成理想。\n\n`Ideal.span ({m} : Set ℤ)` 是由 m 生成的主理想。它的成员正是 m 的倍数。将商类判等与这条成员刻画连接起来。"

Statement (m a b : ℤ) : Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) a = Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) b ↔ m ∣ a-b := by
  Hint "先使用 `Ideal.Quotient.eq` 将商类等式改成差属于理想。"
  Hint (hidden := true) "再使用 `Ideal.mem_span_singleton` 将主理想成员条件化为整除；可用 `rw` 串接。"
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

Conclusion "整数模 m 的同余可以理解为模主理想后的相等。商环把此前的同余算术放进了更一般的代数框架。"

/-- 候选元素属于主理想，当且仅当生成元整除它。 -/
TheoremDoc Ideal.mem_span_singleton as "Ideal.mem_span_singleton" in "环与商环"

/-- 通过代表元之差是否属于理想判断商环元素相等。 -/
TheoremDoc Ideal.Quotient.eq as "Ideal.Quotient.eq" in "环与商环"
NewTheorem Ideal.mem_span_singleton Ideal.Quotient.eq
