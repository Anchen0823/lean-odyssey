import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 5
Title "在两个前提与一个合取间转换"
Introduction "比较依次接收两个证据与一次接收一对证据的规则。\n\n相关练习：[按两种输入拆解规则](../decisions/4)。"

Statement (P Q R : Prop) : (P → Q → R) ↔ ((P ∧ Q) → R) := by
  Hint "取出合取的左右两部分即可应用原规则。输入 `constructor`。"
  Hint (hidden := true) "反向把 p 和 q 配成 ⟨p,q⟩。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro f h`。"
    intro f h
    Hint (strict := true) "从 `{f}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {f} {h}.1 {h}.2`。"
    exact f h.1 h.2
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro g p q`。"
    intro g p q
    Hint (strict := true) "从 `{g}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {g} ⟨{p},{q}⟩`。"
    exact g ⟨p,q⟩

Conclusion "改变输入分组不影响最终能证明的命题。"
