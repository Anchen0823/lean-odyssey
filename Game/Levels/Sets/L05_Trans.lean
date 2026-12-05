import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 5
Title "组合两次包含"
Introduction "把属于 r 的条件沿中间集合 s 传到 t。\n\n相关练习：[交集投影到右侧](../sets/4)。"

Statement (r s t : Set ℕ) (h₁ : r ⊆ s) (h₂ : s ⊆ t) : r ⊆ t := by
  Hint "对同一个成员依次应用两条包含关系。输入 `intro x hx`。"
  Hint (hidden := true) "试着先写出 h₁ hx 的类型，再考虑如何使用 h₂。"
  intro x hx
  Hint (strict := true) "从 `h₂` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact h₂ (h₁ {hx})`。"
  exact h₂ (h₁ hx)

Conclusion "蕴含的组合给出子集关系的传递性。"
