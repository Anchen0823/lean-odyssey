import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 6
Title "双计数一个带标记的成员"
Introduction "先选 k+1 个再标记其中一人，或先选未标记的 k 人再从余者中选一人。\n\n相关练习：[用有限集合实现按大小计数](../binomial/5)。"

Statement (n k : ℕ) : n.choose (k+1) * (k+1) = n.choose k * (n-k) := by
  Hint "两种顺序数的是同一组选中成员和其中的一个标记。输入 `exact Nat.choose_succ_right_eq n k`。"
  Hint (hidden := true) "Nat.choose_succ_right_eq 的因子正好对应两种选择次序。"
  exact Nat.choose_succ_right_eq n k

Conclusion "把除法形式改写为乘法关系，就无需单独处理整除。"

/-- 两种顺序计算有标记成员的子集。 -/
TheoremDoc Nat.choose_succ_right_eq as "Nat.choose_succ_right_eq" in "组合计数"
NewTheorem Nat.choose_succ_right_eq
