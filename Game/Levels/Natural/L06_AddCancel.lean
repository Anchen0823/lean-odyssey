import Game.Metadata

World "Natural"
Level 6
Title "从和式恢复原数"
Introduction "从两边同时加 k 的等式恢复 a = b。\n\n相关练习：[加法如何分组](../natural/5)。"

Statement (a b k : Nat) (h : a + k = b + k) : a = b := by
  Hint "将加在右边的公共项消去。输入 `exact Nat.add_right_cancel h`。"
  Hint (hidden := true) "Nat.add_right_cancel 会从等式 h 中推断公共右项。"
  exact Nat.add_right_cancel h

Conclusion "抵消与上一关的结合律是两种不同性质。"

/-- 从 a + k = b + k 推得 a = b。 -/
TheoremDoc Nat.add_right_cancel as "Nat.add_right_cancel" in "自然数与整除"
NewTheorem Nat.add_right_cancel
