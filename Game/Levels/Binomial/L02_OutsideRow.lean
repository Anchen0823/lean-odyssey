import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 2
Title "无从选择的大小"
Introduction "区分只有一种选法与完全没有选法，处理超过全集大小的情形。\n\n相关练习：[杨辉三角的两条边](../binomial/1)。"

Statement (n k : ℕ) (h : n < k) : n.choose k = 0 := by
  Hint "k 比 n 大时，不存在含 k 个不同元素的子集。输入 `exact Nat.choose_eq_zero_of_lt h`。"
  Hint (hidden := true) "Nat.choose_eq_zero_of_lt 的参数正是题中不等式。"
  exact Nat.choose_eq_zero_of_lt h

Conclusion "三角形边界外补零，使递推能统一处理边缘。"

/-- 人数不足时方案数为零。 -/
TheoremDoc Nat.choose_eq_zero_of_lt as "Nat.choose_eq_zero_of_lt" in "组合计数"
NewTheorem Nat.choose_eq_zero_of_lt
