import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 2
Title "交换两个条件"
Introduction "从一对同时成立的条件构造顺序相反的一对。"

Statement (P Q : Prop) : P ∧ Q → Q ∧ P := by
  Hint "先给前提起名，然后用 constructor 将结论分成两项。"
  Hint (hidden := true) "若 h : P ∧ Q，第一个新目标 Q 对应 h.2。"
  intro h
  constructor
  · exact h.2
  · exact h.1

Conclusion "投影 .1 和 .2 读取合取左、右两项；目标决定取用顺序。"

NewTactic constructor
