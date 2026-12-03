import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 7
Title "再乘上一个因子"
Introduction "寻找求和递推式的乘法版本。\n\n相关练习：[没有因子时的积](../bigops/6)。"

Statement (f : Nat → Nat) (n : Nat) : (∏ i ∈ Finset.range (n + 1), f i) = (∏ i ∈ Finset.range n, f i) * f n := by
  Hint "将 sum_range_succ 的 sum 换为 prod，检查运算也是否相应改变。输入 `exact Finset.prod_range_succ f n`。"
  Hint (hidden := true) "检查 Finset.prod_range_succ f n 与目标的对应关系。"
  exact Finset.prod_range_succ f n

Conclusion "从库定理的命名可以迁移到乘法版本，但初始值与运算都发生了变化。"

/-- 把范围末尾的最后一个因子拆出来。 -/
TheoremDoc Finset.prod_range_succ as "Finset.prod_range_succ" in "有限和与计数"

/-- 把后继次幂拆成原来的幂乘一个因子。 -/
TheoremDoc pow_succ as "pow_succ" in "有限和与计数"
NewTheorem Finset.prod_range_succ pow_succ
