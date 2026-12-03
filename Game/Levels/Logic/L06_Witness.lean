import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 6
Title "搬运一个见证"
Introduction "已知至少一点满足 P，在相同的点建立 Q。\n\n`∃ x, P x` 表示有一个点满足 P。对这样的假设 h 输入 `rcases h with ⟨x, hx⟩`，会同时得到这个点和它的性质。反过来，要证明存在性，输入 `use x` 选点，目标会变成该点要满足的性质。尖括号可以复制 `⟨ ⟩`。\n\n相关练习：[在指定点使用全称命题](../logic/5)。"

Statement (α : Type) (P Q : α → Prop) (step : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x := by
  Hint "拆开存在前提，保留见证与它的性质。输入 `intro h`。"
  Hint (hidden := true) "尝试 `rcases h with ⟨x, hx⟩`，再用 x 作为输出的见证。"
  intro h
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {h} with ⟨x, hx⟩`。"
  rcases h with ⟨x, hx⟩
  Hint "你现在有点 {x} 和它的性质 {hx}。目标在找一个点，先输入 `use {x}`，观察剩下需要证明的性质。"
  use x
  Hint (strict := true) "从 `step` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact step {x} {hx}`。"
  exact step x hx

Conclusion "存在量词包含一个对象，以及关于该对象的证明。"

NewTactic use
