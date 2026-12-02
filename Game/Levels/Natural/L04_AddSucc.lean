import Game.Metadata

World "Natural"
Level 4
Title "两步之后"
Introduction "比较同一个加法递归的两次展开。"

Statement (a b : Nat) : a + (b + 2) = (a + b) + 2 := by
  Hint "数字 2 可视为两次取后继。"
  Hint (hidden := true) "分别展开两次右侧的后继，就能看到相同表达式。"
  rfl

Conclusion "等式来自右参数递归；任意变量作右参数时，还需归纳。"
