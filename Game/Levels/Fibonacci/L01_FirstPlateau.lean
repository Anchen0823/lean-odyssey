import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 1
Title "相邻两项并非总是严格增加"
Introduction "计算开头的三个非零编号项，定位一个等号与随后的严格增长。\n\n相关练习：[两个计数器的守恒量](../invariants/8)。"

Statement : Nat.fib 1 = Nat.fib 2 ∧ Nat.fib 2 < Nat.fib 3 := by
  Hint "可用固定自然数上的可判定计算。输入 `decide`。"
  Hint (hidden := true) "直接 decide，或逐次展开递推。"
  decide

Conclusion "单调与严格单调在起始部分不同。"

/-- 从零与一开始，后两项按相邻和递推的自然数列。 -/
DefinitionDoc Nat.fib as "Nat.fib" in "自然数与整除"
NewDefinition Nat.fib
