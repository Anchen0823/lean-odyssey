import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 5
Title "另一个成员的去留"
Introduction "撤回 a 会不会误删另一件货物 b？已知 `hne : b ≠ a`，现在要证明 b 在删除前后的成员资格完全一致。\n\n目标是 `↔`。一个方向提取原成员证明，另一个方向用已知的不等条件和原成员证明重新构造记录。"

Statement (s : Finset ℕ) (a b : ℕ) (hne : b ≠ a) : b ∈ s.erase a ↔ b ∈ s := by
  Hint "先把 ↔ 拆开。在正向提取原集合的成员条件，在反向则要补全两个条件。"
  Hint (hidden := true) "正向取 `(Finset.mem_erase.mp h).2`；反向用 `⟨hne, h⟩` 构造合取，其中 h 是该分支的成员假设。"
  constructor
  · intro h
    exact (Finset.mem_erase.mp h).2
  · intro h
    exact Finset.mem_erase.mpr ⟨hne, h⟩

Conclusion "除被撤回的编号外，其他成员的资格不变。你已掌握用 `.mp` 拆条件、用 `.mpr` 组条件的两种方向。"
