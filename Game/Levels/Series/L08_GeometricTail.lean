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
Introduction "船上的计算器只允许保留前 k 项几何级数。绘图师希望得到剩余误差的精确公式，而不是只能说它最终会趋于零。\n\n这是独立挑战。题面给出 0≤r<1，请证明任意截断位置的尾部和具有指定形式。"

Statement (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) (k : ℕ) : (1-r)⁻¹ - (∑ i ∈ Finset.range k, r^i) = r^k*(1-r)⁻¹ := by
  have split := (summable_geometric_of_lt_one hr h1).sum_add_tsum_nat_add k
  have tail : (∑' n : ℕ, r^(n+k)) = r^k*(1-r)⁻¹ := by
    simpa [pow_add,mul_comm] using ((hasSum_geometric_of_lt_one hr h1).mul_left (r^k)).tsum_eq
  rw [tail,tsum_geometric_of_lt_one hr h1] at split
  linarith

Conclusion "几何级数尾部仍是相同公比的级数，首项变为 r^k。将总和拆成前缀与尾部后，便得到精确余项 r^k/(1−r)。"

/-- 非负公比严格小于一时，截断 k 项后的精确余项。 -/
theorem OdysseySeries.tail (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) (k : ℕ) : (1-r)⁻¹ - (∑ i ∈ Finset.range k, r^i) = r^k*(1-r)⁻¹ :=
  MyGame.Series.level8 r hr h1 k

/-- 非负公比严格小于一时，截断 k 项后的精确余项。 -/
TheoremDoc OdysseySeries.tail as "OdysseySeries.tail" in "极限与级数"

/-- 非负公比严格小于一时几何级数可求和。 -/
TheoremDoc summable_geometric_of_lt_one as "summable_geometric_of_lt_one" in "极限与级数"
NewTheorem OdysseySeries.tail summable_geometric_of_lt_one
