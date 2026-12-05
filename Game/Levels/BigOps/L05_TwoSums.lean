import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 5
Title "把逐点加法拆开求和"
Introduction "将两列在同一集合上的和拆开。\n\n相关练习：[范围上界的下一项](../bigops/4)。"

Statement (s : Finset Nat) (f g : Nat → Nat) : (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + ∑ i ∈ s, g i := by
  Hint "两侧使用相同的指标集合，所以只需改变加法的分组。输入 `exact Finset.sum_add_distrib`。"
  Hint (hidden := true) "库引理 Finset.sum_add_distrib 可按目标推断全部参数。"
  exact Finset.sum_add_distrib

Conclusion "逐点加法的有限和等于两个有限和之和。"

/-- 有限和在逐点加法上可分配。 -/
TheoremDoc Finset.sum_add_distrib as "Finset.sum_add_distrib" in "有限和与计数"
NewTheorem Finset.sum_add_distrib
