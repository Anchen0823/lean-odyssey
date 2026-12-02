import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 3
Title "拆开删除后的成员条件"
Introduction "把删除后的成员假设还原为排除条件与原集合中的成员条件。"

Statement (s : Finset ℕ) (a b : ℕ) (h : b ∈ s.erase a) : b ≠ a ∧ b ∈ s := by
  Hint "这次从成员关系出发，选择 mem_erase 的 .mp 方向。"
  Hint (hidden := true) "试着把 h 交给 Finset.mem_erase.mp。"
  exact Finset.mem_erase.mp h

Conclusion "合取的第一项说明 b 存活的原因，第二项说明它原来在哪里。"

NewTheorem Finset.mem_erase
