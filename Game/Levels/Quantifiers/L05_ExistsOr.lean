import Game.Metadata
import Lean

World "Quantifiers"
Level 5
Title "存在量词与析取"
Introduction "追踪析取分支中的见证，建立两个存在命题的析取。\n\n相关练习：[全称量词与合取](../quantifiers/4)。"

Statement (α : Type) (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by
  Hint "先打开见证，再对该点所属的分支分类。输入 `constructor`。"
  Hint (hidden := true) "逆向也需要分别打开两个分支各自的见证。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {h} with ⟨x, hp | hq⟩`。"
    rcases h with ⟨x, hp | hq⟩
    ·
      Hint (strict := true) "选择“或”的左项，接下来只需证明这一项。输入 `left`。"
      left
      Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{x}, {hp}⟩`。"
      exact ⟨x, hp⟩
    ·
      Hint (strict := true) "选择“或”的右项，接下来只需证明这一项。输入 `right`。"
      right
      Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。输入 `exact ⟨{x}, {hq}⟩`。"
      exact ⟨x, hq⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {h} with ⟨x, hp⟩ | ⟨x, hq⟩`。"
    rcases h with ⟨x, hp⟩ | ⟨x, hq⟩
    ·
      Hint (strict := true) "这一步可用 `Or.inl`。从 P 的证明构造 P ∨ Q。输入 `exact ⟨{x}, Or.inl {hp}⟩`。"
      exact ⟨x, Or.inl hp⟩
    ·
      Hint (strict := true) "这一步可用 `Or.inr`。从 Q 的证明构造 P ∨ Q。输入 `exact ⟨{x}, Or.inr {hq}⟩`。"
      exact ⟨x, Or.inr hq⟩

Conclusion "两边对见证的要求都在被选中的那个分支中。"
