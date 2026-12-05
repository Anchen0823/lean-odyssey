import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 9
Title "挑战：最小无损编码容量"
Introduction "通信站需要给全部 k 位二进制消息分配整数编号，而且必须保证不同消息不会混淆。\n\n这是独立综合挑战。题面第一部分要求构造与 `Fin (2^k)` 的等价，第二部分要求证明任何更小的编号表都不可能容纳一个单射编码。"

Statement (k : ℕ) : Nonempty ((Fin k → Bool) ≃ Fin (2^k)) ∧ ∀ m < 2^k, ¬ ∃ f : (Fin k → Bool) → Fin m, Function.Injective f := by
  constructor
  · exact ⟨Fintype.equivFinOfCardEq (by simp)⟩
  · intro m hm
    rintro ⟨f,hf⟩
    have capacity := Fintype.card_le_of_injective f hf
    simp at capacity
    omega

Conclusion "恰好 2^k 个编号既足够，也不可再少。这个下界由有限类型的基数决定，与编码算法的具体设计无关。"

/-- 用基数等式构造到指定有限序数的等价。 -/
TheoremDoc Fintype.equivFinOfCardEq as "Fintype.equivFinOfCardEq" in "有限计数"

/-- 单射把源类型的基数限制在目标基数以内。 -/
TheoremDoc Fintype.card_le_of_injective as "Fintype.card_le_of_injective" in "有限计数"
NewTheorem Fintype.equivFinOfCardEq Fintype.card_le_of_injective
