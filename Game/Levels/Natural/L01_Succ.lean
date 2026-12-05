import Game.Metadata

World "Natural"
Level 1
Title "后继就是再走一步"
Introduction "自然数王国的城门旁竖着一排里程碑。每往前走一步，编号就变为 `Nat.succ n`，也就是 n 加一。\n\n这关不需要调用任何定理。先观察自然数加法对右边参数的递归定义：右边是 0 时返回原数，右边是后继时给结果再取一次后继。"

Statement (n : Nat) : Nat.succ n = n + 1 := by
  Hint "右侧的 n + 1 会按自然数加法的定义计算。它与 `Nat.succ n` 有什么关系？"
  Hint (hidden := true) "试试直接输入 `rfl`。"
  rfl

Conclusion "你走到了下一块里程碑。`rfl` 不仅能证明一模一样的式子，也能证明按定义计算后相同的式子。"

NewTactic rfl

/-- 后继把一个自然数送到下一个自然数。例如 Nat.succ 0 = 1。 -/
DefinitionDoc Nat.succ as "Nat.succ" in "自然数与整除"
NewDefinition Nat.succ
