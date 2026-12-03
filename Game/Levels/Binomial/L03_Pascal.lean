import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 3
Title "把新成员分进两种情况"
Introduction "按是否选中最后一个元素，确定两类方案各要从其余 n 个元素里选几个。\n\n相关练习：[无从选择的大小](../binomial/2)。"

Statement (n k : ℕ) : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := by
  Hint "选了最后一个就只需再选 k 个，没有选它就仍需选 k+1 个。输入 `exact Nat.choose_succ_succ' n k`。"
  Hint (hidden := true) "Nat.choose_succ_succ' 接收 n 和 k。"
  exact Nat.choose_succ_succ' n k

Conclusion "两类互斥而且覆盖全部选法，计数相加。"

/-- 分别计数选与不选最后一个元素的方案。 -/
TheoremDoc Nat.choose_succ_succ' as "Nat.choose_succ_succ'" in "组合计数"
NewTheorem Nat.choose_succ_succ'
