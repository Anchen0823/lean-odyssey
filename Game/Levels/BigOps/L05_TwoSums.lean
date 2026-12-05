import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 5
Title "把逐点加法拆开求和"
Introduction "每艘船分别登记食物 f i 和淡水 g i。管理员想验证，先按船合计两类物资再求总量，与先分别统计两类物资再相加，结果是否一致。\n\n两列必须使用同一个指标集合，才能将逐点加法分配到求和外面。"

Statement (s : Finset Nat) (f g : Nat → Nat) : (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + ∑ i ∈ s, g i := by
  Hint "每个指标 i 都贡献 f i 和 g i。两边只是把相同的加数重新分组。"
  Hint (hidden := true) "`Finset.sum_add_distrib` 正是逐点加法的求和公式，试用 `exact`。"
  exact Finset.sum_add_distrib

Conclusion "有限求和对逐点加法满足分配律。以后处理期望、矩阵乘积等包含求和的表达式时，可以用这一性质分离不同部分。"

/-- 有限和在逐点加法上可分配。 -/
TheoremDoc Finset.sum_add_distrib as "Finset.sum_add_distrib" in "有限和与计数"
NewTheorem Finset.sum_add_distrib
