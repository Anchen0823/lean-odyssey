import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 4
Title "被删除的元素"
Introduction "证明从 s 删除 a 后，a 已经不在其中。"

Statement (s : Finset ℕ) (a : ℕ) : a ∉ s.erase a := by
  Hint "否定是通向 False 的函数，先引入成员假设。"
  Hint (hidden := true) "从合取的第一项得到 a ≠ a，它不能接受 rfl。"
  intro h
  Hint "对 {h} 使用 mem_erase.mp。第一项会排除哪个等式？"
  exact (Finset.mem_erase.mp h).1 rfl

Conclusion "任何数都等于自己，因而不可能满足删除条件中的自不等。"

NewTactic rfl
