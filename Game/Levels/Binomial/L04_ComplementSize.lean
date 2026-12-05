import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 4
Title "取补集得到对称项"
Introduction "由取补集的双射解释同一行中关于中心对称的两个系数。\n\n相关练习：[把新成员分进两种情况](../binomial/3)。"

Statement (n k : ℕ) (hk : k ≤ n) : n.choose k = n.choose (n-k) := by
  Hint "注意库引理写的是从 n-k 项到 k 项，目标方向相反。输入 `exact Eq.symm (Nat.choose_symm hk)`。"
  Hint (hidden := true) "用 Eq.symm (Nat.choose_symm hk) 交换等式方向。"
  exact Eq.symm (Nat.choose_symm hk)

Conclusion "每个大小为 k 的子集唯一决定一个大小为 n-k 的补集。"

/-- 大小互补的两个子集层具有相同基数。 -/
TheoremDoc Nat.choose_symm as "Nat.choose_symm" in "组合计数"
NewTheorem Nat.choose_symm
