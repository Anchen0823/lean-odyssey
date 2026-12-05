import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 4
Title "取补集得到对称项"
Introduction "每选出 k 枚钥匙，便唯一留下 n - k 枚未选钥匙。守门人打算用未选集合代替已选集合保存记录。\n\n取补集给出两种固定大小子集之间的双射，因此组合数相等。注意 hk : k ≤ n 保证这里的自然数减法表示真正的剩余数量。"

Statement (n k : ℕ) (hk : k ≤ n) : n.choose k = n.choose (n-k) := by
  Hint "查看 `Nat.choose_symm hk` 的左右两边，比较与当前目标的方向。"
  Hint (hidden := true) "`exact Eq.symm (Nat.choose_symm hk)`。"
  exact Eq.symm (Nat.choose_symm hk)

Conclusion "选中与未选是同一份选择的两种互逆表示。组合数的对称性来自这份一一对应，而不是单纯的代数巧合。"

/-- 大小互补的两个子集层具有相同基数。 -/
TheoremDoc Nat.choose_symm as "Nat.choose_symm" in "二项式计数"
NewTheorem Nat.choose_symm
