import Game.Metadata

World "Natural"
Level 2
Title "零次迭代"
Introduction "从 5 开始往后数零步，会停在 5。把起点换成任意自然数 n，同样会停在 n。Lean 就这样定义自然数加零。\n\n本关还解锁了 `symm`。以后遇到手里的等式方向相反时，输入它可以把目标 x = y 换成 y = x。这道题可以直接按定义计算。\n\n相关练习：[后继就是再走一步](../natural/1)。"

Statement (n : Nat) : n + 0 = n := by
  Hint "从 n 开始往后数零步，还在 n。加法的第二个参数是 0 时，Lean 会把 n + 0 直接算成 n。输入 `rfl`。"
  Hint (hidden := true) "把左边算成 n 以后，目标就是 n = n。rfl 会把这样的等式直接关掉。"
  rfl

Conclusion "这将是下一关的归纳基例。"

/-- 交换等式的两端，把目标转为反方向的等式。 -/
TacticDoc symm
NewTactic symm
