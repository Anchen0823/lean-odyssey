import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 2
Title "插入后怎样成为成员"
Introduction "证明插入新元素时原有成员仍在集合中。"

Statement (s : Finset ℕ) (a b : ℕ) (hb : b ∈ s) : b ∈ insert a s := by
  Hint "mem_insert 把新成员关系写成一个析取。这里已知哪一项？"
  Hint (hidden := true) "Or.inr hb 证明了 b = a ∨ b ∈ s。"
  exact Finset.mem_insert.mpr (Or.inr hb)

Conclusion "构造成员关系时使用等价式的 .mpr 方向。"

NewTheorem Finset.mem_insert
