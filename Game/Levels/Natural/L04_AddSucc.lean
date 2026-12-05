import Game.Metadata

World "Natural"
Level 4
Title "两步之后"
Introduction "从 a + b 出发，向后数两步会到哪里？右边的 a + b + 2 就是 (a + b) + 2。左边把这两步写进了第二个参数 b + 2，Lean 会自己按加法定义计算。\n\n相关练习：[换一侧的零](../natural/3)。"

Statement (a b : Nat) : a + (b + 2) = (a + b) + 2 := by
  Hint "两边按定义都会算成在 a + b 上加一、再加一。输入 `rfl`，让 Lean 做这次计算并核对两边。"
  Hint (hidden := true) "如果你试了 `simp [Nat.succ]`，看到没有进展也可以直接换成 `rfl`。这里提到“后继”是为了解释 + 2 的含义。"
  rfl

Conclusion "等式来自右参数递归；任意变量作右参数时，还需归纳。"
