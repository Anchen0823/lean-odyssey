import Game.Metadata

World "Natural"
Level 7
Title "两个相同的后继"
Introduction "用线性自然数算术整理后继。"

Statement (n : Nat) : (n + 1) + (n + 1) = (n + n) + 2 := by
  Hint "先数一数两侧的 n 与常数分别有几个。"
  Hint (hidden := true) "omega 会把 n + n 表示为同一未知数的两倍。"
  omega

Conclusion "omega 可以验证线性整数和自然数约束。"

/-- omega 处理自然数与整数的线性约束。 -/
TacticDoc omega
NewTactic omega
