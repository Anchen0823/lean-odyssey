import Game.Metadata

World "Natural"
Level 7
Title "两个相同的后继"
Introduction "用线性自然数算术整理后继。\n\n`omega` 可以处理自然数和整数中的线性加减、相等与大小关系。把它单独输入一行，Lean 会检查当前目标是否由这些算术关系推出。\n\n相关练习：[从和式恢复原数](../natural/6)。"

Statement (n : Nat) : (n + 1) + (n + 1) = (n + n) + 2 := by
  Hint "先数一数两侧的 n 与常数分别有几个。输入 `omega`。"
  Hint (hidden := true) "omega 会把 n + n 表示为同一未知数的两倍。"
  omega

Conclusion "omega 可以验证线性整数和自然数约束。"

/-- omega 处理自然数与整数的线性约束。 -/
TacticDoc omega
NewTactic omega
