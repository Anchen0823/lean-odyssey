import Game.Metadata

World "Natural"
Level 2
Title "零次迭代"
Introduction "路标上有一段空行程：在 n 的位置不再往前走，最终仍在 n。\n\n`n + 0` 正好对应加法递归的基例。看看能否只用定义解决目标。"

Statement (n : Nat) : n + 0 = n := by
  Hint "加法对右边的参数递归，而右边恰好是 0。"
  Hint (hidden := true) "直接尝试 `rfl`。"
  rfl

Conclusion "不走任何一步，位置自然不变。这就是加法的零分支。下一关把 0 换到左侧，看看情况有什么不同。"

/-- 交换等式的两端，把目标转为反方向的等式。 -/
TacticDoc symm
NewTactic symm
