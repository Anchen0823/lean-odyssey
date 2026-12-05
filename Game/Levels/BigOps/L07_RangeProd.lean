import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 7
Title "再乘上一个因子"
Introduction "校准仪器已经使用 n 个缩放因子。再执行一次缩放时，新记录只需乘上编号为 n 的因子。\n\n对照第 4 关的求和递推式，找出与之对应的乘积定理。"

Statement (f : Nat → Nat) (n : Nat) : (∏ i ∈ Finset.range (n + 1), f i) = (∏ i ∈ Finset.range n, f i) * f n := by
  Hint "范围新增的指标仍是 n，区别在于这次使用乘法。"
  Hint (hidden := true) "输入 `exact Finset.prod_range_succ f n`。"
  exact Finset.prod_range_succ f n

Conclusion "求和与乘积具有相似的递推结构。`sum_range_succ` 和 `prod_range_succ` 的名称体现了这层联系，但运算和单位元并不相同。"

/-- 把范围末尾的最后一个因子拆出来。 -/
TheoremDoc Finset.prod_range_succ as "Finset.prod_range_succ" in "有限和与计数"

/-- 把后继次幂拆成原来的幂乘一个因子。 -/
TheoremDoc pow_succ as "pow_succ" in "有限和与计数"
NewTheorem Finset.prod_range_succ pow_succ
