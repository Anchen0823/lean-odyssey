import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 4
Title "交集投影到右侧"
Introduction "子集包含要求对每个元素传递成员关系。"

Statement (s t : Set ℕ) : s ∩ t ⊆ t := by
  Hint "引入任意元素与交集假设，再选投影。"
  Hint (hidden := true) "若 hx : x ∈ s ∩ t，目标需要 hx.2。"
  intro x hx
  exact hx.2

Conclusion "子集关系是一条逐元素的蕴含。"
