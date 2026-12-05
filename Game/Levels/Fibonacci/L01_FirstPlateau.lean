import Game.Metadata
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Fibonacci"
Level 1
Title "相邻两项并非总是严格增加"
Introduction "王国的计数器从 0、1 开始，每次将最近两项相加，生成下一项。这就是 `Nat.fib`。\n\n记录员发现最初的两个正数项相等，而随后一项更大。先核验题面这两个具体的比较，别急着断言整个数列严格递增。"

Statement : Nat.fib 1 = Nat.fib 2 ∧ Nat.fib 2 < Nat.fib 3 := by
  Hint "两个目标都是固定自然数上的可判定命题。"
  Hint (hidden := true) "输入 `decide`，Lean 会核验两个具体比较。"
  decide

Conclusion "斐波那契数列从 1、1、2 开始。严格增长的结论需要注意下标范围；有限个边界情形有时决定了定理应当怎样陈述。"

/-- 从零与一开始，后两项按相邻和递推的自然数列。 -/
DefinitionDoc Nat.fib as "Nat.fib" in "自然数与整除"
NewDefinition Nat.fib
