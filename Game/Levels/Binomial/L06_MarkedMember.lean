import Game.Metadata
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

World "Binomial"
Level 6
Title "双计数一个带标记的成员"
Introduction "迷宫的新任务要求选 k + 1 名队员，并指定其中一人持有地图。调度员发现，可以先选全队再指定队长，也可以先选 k 名普通队员再从剩余人员中指定队长。\n\n两种方法统计的是同一类带标记的对象，因此得到一个乘法等式。"

Statement (n k : ℕ) : n.choose (k+1) * (k+1) = n.choose k * (n-k) := by
  Hint "第一种方法有 n.choose (k+1) 种队伍，每队有 k+1 种标记方式；另一种方法如何计数？"
  Hint (hidden := true) "`exact Nat.choose_succ_right_eq n k`。"
  exact Nat.choose_succ_right_eq n k

Conclusion "双计数通过改变选择顺序得到恒等式。使用乘法形式还能避免先除以 k + 1 再处理自然数整除的额外问题。"

/-- 两种顺序计算有标记成员的子集。 -/
TheoremDoc Nat.choose_succ_right_eq as "Nat.choose_succ_right_eq" in "二项式计数"
NewTheorem Nat.choose_succ_right_eq
