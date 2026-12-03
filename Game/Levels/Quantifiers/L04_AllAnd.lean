import Game.Metadata
import Lean

World "Quantifiers"
Level 4
Title "全称量词与合取"
Introduction "把每一点满足的两项条件拆成两条全称命题。\n\n相关练习：[一个反例足以推翻全称](../quantifiers/3)。"

Statement (α : Type) (P Q : α → Prop) : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) := by
  Hint "正向先拆结论的合取。反向让两项条件作用在同一个 x。输入 `constructor`。"
  Hint (hidden := true) "把 h x 的 .1 和 .2 分别用于两个全称结论。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "目标要求同时完成两项。拆分后先处理当前项，完成它才会轮到下一项。输入 `constructor`。"
    constructor
    ·
      Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x`。"
      intro x
      Hint (strict := true) "从 `({h}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact ({h} {x}).1`。"
      exact (h x).1
    ·
      Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x`。"
      intro x
      Hint (strict := true) "从 `({h}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact ({h} {x}).2`。"
      exact (h x).2
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h x`。"
    intro h x
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨{h}.1 {x}, {h}.2 {x}⟩`。"
    exact ⟨h.1 x, h.2 x⟩

Conclusion "同一个 x 的两项证明可分别投影，也可重新配对。"
