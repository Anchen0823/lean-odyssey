import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 5
Title "在指定点使用全称命题"
Introduction "给定逐点蕴含与处处成立的前提，证明结论也处处成立。"

Statement (α : Type) (P Q : α → Prop) (step : ∀ x, P x → Q x) (allP : ∀ x, P x) : ∀ x, Q x := by
  Hint "把目标中的任意点取名为 x，再把两条假设用到同一点。"
  Hint (hidden := true) "从 step x : P x → Q x 出发寻找 P x。"
  intro x
  Hint "先读 {step} 在当前点的类型。它还需要什么？"
  exact step x (allP x)

Conclusion "使用全称假设等同于向函数提供参数。"
