import Game.Metadata

World "Natural"
Level 2
Title "零次迭代"
Introduction "从加法的递归基例读出与零相加的结果。"

Statement (n : Nat) : n + 0 = n := by
  Hint "考虑第二个参数为零时的定义。"
  Hint (hidden := true) "把 n + 0 代入加法的零分支。"
  rfl

Conclusion "这将是下一关的归纳基例。"

/-- 交换等式的两端，把目标转为反方向的等式。 -/
TacticDoc symm
NewTactic symm
