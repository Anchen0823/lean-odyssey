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
Introduction "船上的计算器已经求出前 k 项，但绘图师还想知道没算进去的部分究竟是多少。\n\n`Summable f` 表示 f 可求和，`∑' n, f n` 是无穷和。先用可求和性将总和拆成 `Finset.range k` 上的有限前缀与从第 k 项开始的无穷尾和，再将前缀移到等式另一侧。"

Statement (f : ℕ → ℝ) (h : Summable f) (k : ℕ) : (∑' n, f n) - (∑ i ∈ Finset.range k, f i) = ∑' n, f (n+k) := by
  Hint "用 `have eqn := h.sum_add_tsum_nat_add k` 取得前缀加尾和等于总和的等式。"
  Hint (hidden := true) "用 `linarith` 将该等式整理成题面需要的总和减前缀。"
  have eqn := h.sum_add_tsum_nat_add k
  linarith

Conclusion "截断误差恰好等于剩余级数的和。注意前缀包含 0 到 k−1 项，因此第 k 项属于尾部，而不是已经计算的部分。"

/-- 存在可由部分和逼近的无穷和。 -/
DefinitionDoc Summable as "Summable" in "极限与微积分"

/-- 总和等于前 k 项加上从第 k 项开始的尾和。 -/
TheoremDoc Summable.sum_add_tsum_nat_add as "Summable.sum_add_tsum_nat_add" in "极限与级数"
NewDefinition Summable
NewTheorem Summable.sum_add_tsum_nat_add
