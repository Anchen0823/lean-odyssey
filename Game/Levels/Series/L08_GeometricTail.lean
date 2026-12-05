import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 8
Title "挑战：给出任意截断位置的精确误差"
Introduction "对任意非负且严格小于一的公比，给出前 k 项几何和的精确余项。\n\n给定截断位置 k，题目要求精确余项；注意第一项被略去的幂次。 需要回看相关练习时，可打开[求一个交错级数](../series/7)。"

Statement (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) (k : ℕ) : (1-r)⁻¹ - (∑ i ∈ Finset.range k, r^i) = r^k*(1-r)⁻¹ := by
  have split := (summable_geometric_of_lt_one hr h1).sum_add_tsum_nat_add k
  have tail : (∑' n : ℕ, r^(n+k)) = r^k*(1-r)⁻¹ := by
    simpa [pow_add,mul_comm] using ((hasSum_geometric_of_lt_one hr h1).mul_left (r^k)).tsum_eq
  rw [tail,tsum_geometric_of_lt_one hr h1] at split
  linarith

Conclusion "保留了公比和截断位置的精确依赖，因此可以计算误差预算。"

/-- 非负公比严格小于一时，截断 k 项后的精确余项。 -/
theorem OdysseySeries.tail (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) (k : ℕ) : (1-r)⁻¹ - (∑ i ∈ Finset.range k, r^i) = r^k*(1-r)⁻¹ :=
  MyGame.Series.level8 r hr h1 k

/-- 非负公比严格小于一时，截断 k 项后的精确余项。 -/
TheoremDoc OdysseySeries.tail as "OdysseySeries.tail" in "极限与级数"

/-- 非负公比严格小于一时几何级数可求和。 -/
TheoremDoc summable_geometric_of_lt_one as "summable_geometric_of_lt_one" in "极限与级数"
NewTheorem OdysseySeries.tail summable_geometric_of_lt_one
