import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 5
Title "在两个前提与一个合取间转换"
Introduction "比较依次接收两个证据与一次接收一对证据的规则。"

Statement (P Q R : Prop) : (P → Q → R) ↔ ((P ∧ Q) → R) := by
  Hint "取出合取的左右两部分即可应用原规则。"
  Hint (hidden := true) "反向把 p 和 q 配成 ⟨p,q⟩。"
  constructor
  · intro f h
    exact f h.1 h.2
  · intro g p q
    exact g ⟨p,q⟩

Conclusion "改变输入分组不影响最终能证明的命题。"
