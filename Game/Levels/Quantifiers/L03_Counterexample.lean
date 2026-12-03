import Game.Metadata
import Lean

World "Quantifiers"
Level 3
Title "一个反例足以推翻全称"
Introduction "从反例构造全称命题的否定。\n\n相关练习：[排除所有见证](../quantifiers/2)。"

Statement (α : Type) (P : α → Prop) : (∃ x, ¬ P x) → ¬ (∀ x, P x) := by
  Hint "把给定反例的 x 放进全称命题。输入 `intro he hall`。"
  Hint (hidden := true) "若 hn : ¬ P x，则 hall x 正是一个被排除的证明。"
  intro he hall
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {he} with ⟨x, hn⟩`。"
  rcases he with ⟨x, hn⟩
  Hint (strict := true) "从 `{hn}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {hn} ({hall} {x})`。"
  exact hn (hall x)

Conclusion "全称命题必须覆盖每个点，所以只需一个反例。"
