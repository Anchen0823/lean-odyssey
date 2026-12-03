import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 9
Title "挑战：最小无损编码容量"
Introduction "给长度 k 的二进制消息提供有限整数编号，证明恰好有一种容量界，任何更小的编号表都无法单射编码。\n\n容量界包含可达到和不可再缩小两层意思，单给出一种编码只覆盖其中一层。 需要回看相关练习时，可打开[第二步选择数依赖第一步](../modelcounts/7)。"

Statement (k : ℕ) : Nonempty ((Fin k → Bool) ≃ Fin (2^k)) ∧ ∀ m < 2^k, ¬ ∃ f : (Fin k → Bool) → Fin m, Function.Injective f := by
  constructor
  · exact ⟨Fintype.equivFinOfCardEq (by simp)⟩
  · intro m hm
    rintro ⟨f,hf⟩
    have capacity := Fintype.card_le_of_injective f hf
    simp at capacity
    omega

Conclusion "这里的下界适用于任何编码函数，而合适大小的编号表确实能实现。"

/-- 用基数等式构造到指定有限序数的等价。 -/
TheoremDoc Fintype.equivFinOfCardEq as "Fintype.equivFinOfCardEq" in "有限集合"

/-- 单射把源类型的基数限制在目标基数以内。 -/
TheoremDoc Fintype.card_le_of_injective as "Fintype.card_le_of_injective" in "有限集合"
NewTheorem Fintype.equivFinOfCardEq Fintype.card_le_of_injective
