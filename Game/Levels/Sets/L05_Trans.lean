import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 5
Title "组合两次包含"
Introduction "三张管辖图的范围层层包含：r 在 s 内，s 又在 t 内。登记员想直接确认 r 是否在 t 内。\n\n任取 x ∈ r，先使用第一条包含关系得到 x ∈ s，再将这个结果交给第二条包含关系。"

Statement (r s t : Set ℕ) (h₁ : r ⊆ s) (h₂ : s ⊆ t) : r ⊆ t := by
  Hint "先用 `intro x hx` 取得 r 中的任意成员。注意两条包含关系都要作用于这个 x。"
  Hint (hidden := true) "`h₁ hx` 证明 x ∈ s；`h₂` 正好需要这份证明。可以嵌套使用两条假设。"
  intro x hx
  exact h₂ (h₁ hx)

Conclusion "包含关系的传递性来自两个蕴含的复合。只要中间集合对应，便能把这类证明串成更长的证据链。"
