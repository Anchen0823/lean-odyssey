import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 6
Title "差集中的排除条件"
Introduction "海图上的 s 是原航行区域，t 是临时封闭区。绘图师在新图中删去了 t 覆盖的所有位置。\n\n`s \\ t` 表示差集。属于差集意味着同时满足「属于 s」和「不属于 t」，并不意味着 s 与 t 本来互不相交。"

Statement (s t : Set ℕ) (x : ℕ) (h : x ∈ s \ t) : x ∉ t := by
  Hint "把 h 展开为 `x ∈ s ∧ x ∉ t`。当前目标是哪一项？"
  Hint (hidden := true) "`exact h.2` 取出排除条件。"
  exact h.2

Conclusion "封闭区域中的位置不会出现在差集中。你用的是差集成员的第二项，而不是试图通过计算证明整片海域不相交。"
