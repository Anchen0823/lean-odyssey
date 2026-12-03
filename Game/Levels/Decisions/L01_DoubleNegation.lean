import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 1
Title "从证据排除反证"
Introduction "持有 P 的一个证明时，说明为何任何否定 P 的假设都会产生矛盾。\n\n相关练习：[交换量词会怎样](../quantifiers/7)。"

Statement (P : Prop) : P → ¬¬P := by
  Hint "否定是以 False 为结论的函数。输入 `intro p np`。"
  Hint (hidden := true) "先引入 P 的证据，再引入否定它的假设。"
  intro p np
  Hint (strict := true) "从 `{np}` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact {np} {p}`。"
  exact np p

Conclusion "双重否定能由正面证据构造出来。"
