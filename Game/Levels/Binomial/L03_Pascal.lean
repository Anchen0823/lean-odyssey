import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 3
Title "把新成员分进两种情况"
Introduction "守门人在原来的 n 枚钥匙外又加了一枚新钥匙。现在需要选 k + 1 枚，他想知道总方案数如何由原来的方案数得到。\n\n分成两类：包含新钥匙的方案还要从旧钥匙中选 k 枚；不包含新钥匙的方案仍要选 k + 1 枚。"

Statement (n k : ℕ) : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := by
  Hint "分别数包含新钥匙和不包含新钥匙的方案。它们对应右边哪两个组合数？"
  Hint (hidden := true) "使用 `exact Nat.choose_succ_succ' n k`。"
  exact Nat.choose_succ_succ' n k

Conclusion "两类方案不重叠，而且覆盖所有选择，因此基数相加。这就是杨辉三角的帕斯卡递推式，也解释了后续很多组合递推的来源。"

/-- 分别计数选与不选最后一个元素的方案。 -/
TheoremDoc Nat.choose_succ_succ' as "Nat.choose_succ_succ'" in "二项式计数"
NewTheorem Nat.choose_succ_succ'
