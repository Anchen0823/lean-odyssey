import Game.Metadata
import Lean

World "Quantifiers"
Level 2
Title "排除所有见证"
Introduction "把不存在见证和逐点排除互相转化。\n\n相关练习：[逆否推理](../quantifiers/1)。"

Statement (α : Type) (P : α → Prop) : (¬ ∃ x, P x) ↔ ∀ x, ¬ P x := by
  Hint "先拆 iff。正向要用任意 x 构出一个被禁止的见证。输入 `constructor`。"
  Hint (hidden := true) "若 hx : P x，则 ⟨x, hx⟩ 会推翻不存在见证的假设。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hn x hx`。"
    intro hn x hx
    Hint (strict := true) "从 `{hn}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {hn} ⟨{x}, {hx}⟩`。"
    exact hn ⟨x, hx⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro hall he`。"
    intro hall he
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {he} with ⟨x, hx⟩`。"
    rcases he with ⟨x, hx⟩
    Hint (strict := true) "从 `{hall}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {hall} {x} {hx}`。"
    exact hall x hx

Conclusion "两个方向分别使用了存在量词的构造和消去。"
