import Game.Levels.Series.L08_GeometricTail
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 9
Title "挑战：二分预算的剩余额度"
Introduction "每轮支出依次为 1、1/2、1/4 等。证明任意截断点的剩余量非负，并且再执行一轮后剩余量恰好减半。\n\n结论既涉及本轮剩余量的符号，也涉及相邻两轮的比例。 需要回看相关练习时，可打开[求一个交错级数](../series/7)。"

Statement (k : ℕ) : 0 ≤ (2:ℝ)-(∑ i ∈ Finset.range k, (1/2:ℝ)^i) ∧ 2-(∑ i ∈ Finset.range (k+1), (1/2:ℝ)^i) = (2-(∑ i ∈ Finset.range k, (1/2:ℝ)^i))/2 := by
  have tail := OdysseySeries.tail (1/2) (by norm_num) (by norm_num) k
  have next := OdysseySeries.tail (1/2) (by norm_num) (by norm_num) (k+1)
  norm_num at tail next
  constructor
  · rw [tail]
    positivity
  · rw [tail,next,pow_succ]
    ring

Conclusion "从一般的截断定理得到了可反复使用的二分预算规则。"
