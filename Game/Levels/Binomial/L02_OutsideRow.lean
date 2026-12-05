import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 2
Title "无从选择的大小"
Introduction "下一扇门要求从 n 枚钥匙中选出 k 枚不同的钥匙，却注明 k > n。这次不是只有一种特殊选法，而是没有任何合法选法。\n\n组合数在超过全集大小时取零，题面的 h 正是这一条件。"

Statement (n k : ℕ) (h : n < k) : n.choose k = 0 := by
  Hint "已有 h : n < k，寻找在选择数超过全集大小时组合数为零的引理。"
  Hint (hidden := true) "`exact Nat.choose_eq_zero_of_lt h`。"
  exact Nat.choose_eq_zero_of_lt h

Conclusion "边界上的 1 和边界外的 0 有不同的计数意义。将不可能的大小层定义为零，可以统一处理帕斯卡递推的边缘情形。"

/-- 人数不足时方案数为零。 -/
TheoremDoc Nat.choose_eq_zero_of_lt as "Nat.choose_eq_zero_of_lt" in "二项式计数"
NewTheorem Nat.choose_eq_zero_of_lt
