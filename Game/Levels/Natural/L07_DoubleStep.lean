import Game.Metadata

World "Natural"
Level 7
Title "两个相同的后继"
Introduction "两支队伍各走 n + 1 步，记录员想把两段路程合并成一项 n + n 再加 2。\n\n这些表达式只含线性自然数算术；在理解它们为什么相等后，可以使用 `omega` 完成机械整理。"

Statement (n : Nat) : (n + 1) + (n + 1) = (n + n) + 2 := by
  Hint "数一数两边分别有几个 n 和几个 1，是否相同？"
  Hint (hidden := true) "用 `omega` 验证这条线性算术等式。"
  omega

Conclusion "合计正确。`omega` 适合自然数与整数的线性约束，但不能把任意非线性乘法也当作同类问题。"

/-- omega 处理自然数与整数的线性约束。 -/
TacticDoc omega
NewTactic omega
