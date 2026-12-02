import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 1
Title "从证据排除反证"
Introduction "持有 P 的一个证明时，说明为何任何否定 P 的假设都会产生矛盾。"

Statement (P : Prop) : P → ¬¬P := by
  Hint "否定是以 False 为结论的函数。"
  Hint (hidden := true) "先引入 P 的证据，再引入否定它的假设。"
  intro p np
  exact np p

Conclusion "双重否定能由正面证据构造出来。"
