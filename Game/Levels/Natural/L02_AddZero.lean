import Game.Metadata

World "Natural"
Level 2
Title "零次迭代"
Introduction "从加法的递归基例读出与零相加的结果。\n\n这一关可以继续用 `rfl`。还有一种调换方向的写法：面对 `x = y` 时输入 `symm`，目标会变成 `y = x`。当手里的等式方向相反时可以这样用。\n\n相关练习：[后继就是再走一步](../natural/1)。"

Statement (n : Nat) : n + 0 = n := by
  Hint "从 n 开始往后数零步，还在 n。加法的第二个参数是 0 时，Lean 会把 n + 0 直接算成 n。输入 `rfl`。"
  Hint (hidden := true) "输入 `rfl`，让 Lean 按定义计算并比较两边。"
  rfl

Conclusion "这将是下一关的归纳基例。"

/-- 交换等式的两端，把目标转为反方向的等式。 -/
TacticDoc symm
NewTactic symm
