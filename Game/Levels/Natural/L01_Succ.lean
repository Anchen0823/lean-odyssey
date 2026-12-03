import Game.Metadata

World "Natural"
Level 1
Title "后继就是再走一步"
Introduction "比较后继和加一的定义。\n\n输入 `rfl` 会要求 Lean 按定义计算等式两端。比如自然数的后继 `Nat.succ 2` 算出来就是 3，所以 `rfl` 能证明 `Nat.succ 2 = 3`。\n\n相关练习：[把假设交还给目标](../logic/1)。"

Statement (n : Nat) : Nat.succ n = n + 1 := by
  Hint "自然数加法在第二个参数上递归。输入 `rfl`。"
  Hint (hidden := true) "比较 Nat.succ n 与 n + 1，尝试只做定义化简。"
  rfl

Conclusion "Lean 只展开定义就能看出两边相等。"

NewTactic rfl

/-- 后继把一个自然数送到下一个自然数。例如 Nat.succ 0 = 1。 -/
DefinitionDoc Nat.succ as "Nat.succ" in "自然数与整除"
NewDefinition Nat.succ
