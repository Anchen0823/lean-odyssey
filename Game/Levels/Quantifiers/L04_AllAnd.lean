import Game.Metadata
import Lean

World "Quantifiers"
Level 4
Title "全称量词与合取"
Introduction "把每一点满足的两项条件拆成两条全称命题。"

Statement (α : Type) (P Q : α → Prop) : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) := by
  Hint "正向先拆结论的合取。反向让两项条件作用在同一个 x。"
  Hint (hidden := true) "把 h x 的 .1 和 .2 分别用于两个全称结论。"
  constructor
  · intro h
    constructor
    · intro x
      exact (h x).1
    · intro x
      exact (h x).2
  · intro h x
    exact ⟨h.1 x, h.2 x⟩

Conclusion "同一个 x 的两项证明可分别投影，也可重新配对。"
