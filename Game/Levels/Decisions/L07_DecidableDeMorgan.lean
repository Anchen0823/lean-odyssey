import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 7
Title "用一个可判定条件定位失败"
Introduction "不能同时满足 P 与 Q，并且可以判定 P。给出一个确定的失败分支。\n\n相关练习：[由一个失败前提排除合取](../decisions/6)。"

Statement (P Q : Prop) [Decidable P] : ¬(P ∧ Q) → ¬P ∨ ¬Q := by
  Hint "先判定 P。若 P 成立，Q 会导致被禁止的合取。输入 `intro h`。"
  Hint (hidden := true) "用 by_cases p : P 后决定给 Or.inl 还是 Or.inr。"
  intro h
  Hint (strict := true) "给出要判断的命题，分别处理它成立和它不成立的两种情况。输入 `by_cases p : P`。"
  by_cases p : P
  ·
    Hint (strict := true) "这一步可用 `Or.inr`。从 Q 的证明构造 P ∨ Q。证明 insert 后仍保留原成员时可以使用这个方向。"
    Hint (strict := true) (hidden := true) "输入 `exact Or.inr (fun q => {h} ⟨{p},q⟩)`。"
    exact Or.inr (fun q => h ⟨p,q⟩)
  ·
    Hint (strict := true) "这一步可用 `Or.inl`。从 P 的证明构造 P ∨ Q。输入 `exact Or.inl {p}`。"
    exact Or.inl p

Conclusion "只需能够判定其中一个条件。"
