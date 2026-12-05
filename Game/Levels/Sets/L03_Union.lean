import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 3
Title "把成员送入并集"
Introduction "绘图师把两个补给区域合并到一张海图上。只要 x 在其中任何一个区域，就应该出现在合并后的图上。\n\n`∪` 表示并集。这里已知 x 属于右边的集合 t，目标只要求至少一个成员条件成立。"

Statement (s t : Set ℕ) (x : ℕ) (ht : x ∈ t) : x ∈ s ∪ t := by
  Hint "并集成员对应 `x ∈ s ∨ x ∈ t`。已有的 ht 证明了哪一侧？"
  Hint (hidden := true) "`Or.inr ht` 构造右侧成立的析取，可用 `exact` 提交。"
  exact Or.inr ht

Conclusion "合并后的图已经包含 x。交集需要两份证据，并集只需其中一份；这是合取与析取在集合中的具体表现。"
