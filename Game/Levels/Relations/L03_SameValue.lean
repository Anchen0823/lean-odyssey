import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 3
Title "由函数值划分类别"
Introduction "把输出相等看作输入之间的关系，逐项验证等价性。"

Statement (f : Nat → Int) : Equivalence (fun x y => f x = f y) := by
  Hint "三项任务变成等式的自反、对称和传递。"
  Hint (hidden := true) "用 constructor 后，以 rfl、Eq.symm、Eq.trans 处理三个目标。"
  constructor
  · intro x
    rfl
  · intro x y h
    exact Eq.symm h
  · intro x y z hxy hyz
    exact Eq.trans hxy hyz

Conclusion "函数可以合并不同输入，输出值相同的输入构成一个类。"
