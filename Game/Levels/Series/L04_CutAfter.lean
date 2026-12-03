import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 4
Title "精确拆开前缀与尾和"
Introduction "从可求和性推出，截断后的误差恰好等于剩余级数的和。\n\n相关练习：[两条误差序列的线性组合](../series/3)。"

Statement (f : ℕ → ℝ) (h : Summable f) (k : ℕ) : (∑' n, f n) - (∑ i ∈ Finset.range k, f i) = ∑' n, f (n+k) := by
  Hint "先写出有限前缀加尾和等于总和。输入 `have eqn := h.sum_add_tsum_nat_add k`。"
  Hint (hidden := true) "右侧下标从 n+k 开始，第 k 项属于尾部。"
  have eqn := h.sum_add_tsum_nat_add k
  Hint (strict := true) "把当前目标与已有的线性等式、不等式一起比较。若额外提供了事实，放在方括号内。输入 `linarith`。"
  linarith

Conclusion "截断误差是一个新的级数，后面的估计都从这个恒等式开始。"

/-- 存在可由部分和逼近的无穷和。 -/
DefinitionDoc Summable as "Summable" in "极限与微积分"

/-- 总和等于前 k 项加上从第 k 项开始的尾和。 -/
TheoremDoc Summable.sum_add_tsum_nat_add as "Summable.sum_add_tsum_nat_add" in "极限与级数"
NewDefinition Summable
NewTheorem Summable.sum_add_tsum_nat_add
