import Game.Metadata

World "Natural"
Level 6
Title "从和式恢复原数"
Introduction "两支队伍从不同位置出发，又各自走了 k 步，最终位置相同。记录员问，它们原来是否就在同一个位置？\n\n这不是结合律，而是加法的右消去律。寻找能接收已有等式 `h` 的定理。"

Statement (a b k : Nat) (h : a + k = b + k) : a = b := by
  Hint "目标是原来的两个数相等。现有假设中，两边都有同一个右加项。"
  Hint (hidden := true) "`exact Nat.add_right_cancel h` 能使用这个公共项的消去规则。"
  exact Nat.add_right_cancel h

Conclusion "公共路程被消去了。`Nat.add_right_cancel` 能从 a + k = b + k 得出 a = b，不需要手动使用减法。"

/-- 从 a + k = b + k 推得 a = b。 -/
TheoremDoc Nat.add_right_cancel as "Nat.add_right_cancel" in "自然数与整除"
NewTheorem Nat.add_right_cancel
